<#
.SYNOPSIS
    End-to-end AWS EC2 Graviton (t4g.nano) setup, AMI upload, boot, and cleanup for OS 4.0.

.DESCRIPTION
    Idempotent Windows PowerShell helper that:
      1. Ensures AWS CLI v2 is installed (via winget if missing).
      2. Verifies AWS login for the chosen profile/region (or launches `aws configure sso` / `aws sso login`).
      3. Enables EC2 Serial Console access in the target region.
      4. Ensures a `Project=os4` security group (`os4-ec2-sg`) exists (port 4000 scoped to your current IP).
      5. Builds the 1 GiB UEFI GPT disk image (`build/ec2-disk.img`) inside the `os4` Docker container.
      6. Uploads only the non-zero 512 KiB blocks (~2.5 MiB) via AWS EBS Direct APIs inside a disposable
         Python+boto3 container (no host Python/boto3 needed) and registers an `arm64` UEFI ENA AMI.
      7. Launches a `t4g.nano` tagged `Project=os4` with a 1 GiB gp3 data volume and polls serial console output.

    All resources are tagged `Project=os4` and restricted to `t4g.*` instances (DECISIONS.md #152).

.EXAMPLES
    # Offline check (builds GPT image and verifies CRCs/blocks without touching AWS):
    .\tools\ec2-setup.ps1 -DryRun

    # Full AWS setup + AMI upload + live t4g.nano boot:
    .\tools\ec2-setup.ps1 -Profile os4 -Region eu-west-2

    # Fetch latest serial console output for an instance:
    .\tools\ec2-setup.ps1 -Profile os4 -Region eu-west-2 -Console i-0123456789abcdef0

    # Terminate all Project=os4 instances (add -AllAmis to also delete AMIs & snapshots):
    .\tools\ec2-setup.ps1 -Profile os4 -Region eu-west-2 -Cleanup
    .\tools\ec2-setup.ps1 -Profile os4 -Region eu-west-2 -Cleanup -AllAmis
#>

[CmdletBinding()]
param(
    [string]$Profile = "os4",
    [string]$Region = "eu-west-2",
    [string]$InstanceType = "t4g.nano",
    [int]$DataVolumeGb = 1,
    [switch]$DryRun,
    [switch]$UploadOnly,
    [string]$AmiId = "",
    [string]$Console = "",
    [switch]$Cleanup,
    [switch]$AllAmis,
    [switch]$UseAccessKey
)

# PowerShell 5.1 turns native-command stderr warnings into terminating errors under "Stop";
# keep "Continue" and check $LASTEXITCODE explicitly after every external command.
$ErrorActionPreference = "Continue"

# Repo root is the parent of tools/
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
Set-Location $RepoRoot

function Write-Step([string]$Msg) {
    Write-Host ""
    Write-Host "==> $Msg" -ForegroundColor Cyan
}

function Require-Docker {
    $null = Get-Command docker -ErrorAction SilentlyContinue
    if (-not $?) {
        throw "docker not found on PATH. Start Rancher Desktop (dockerd/moby) and ensure docker is on PATH."
    }
    docker info *> $null
    if ($LASTEXITCODE -ne 0) {
        throw "Docker daemon is not responding. Start Rancher Desktop and retry."
    }
}

function Run-Boto3Container([string[]]$Ec2AmiArgs) {
    $awsDir = Join-Path $env:USERPROFILE ".aws"
    if (-not (Test-Path $awsDir)) {
        throw "AWS credentials directory not found at $awsDir"
    }
    # Use a tiny cached helper image with boto3 so subsequent runs are instant
    $helperImage = "os4-aws-helper:local"
    docker image inspect $helperImage *> $null
    if ($LASTEXITCODE -ne 0) {
        Write-Step "Building local Python+boto3 helper image ($helperImage) once"
        $dockerfile = "FROM python:3.12-slim`nRUN pip install --no-cache-dir boto3`n"
        $dockerfile | docker build -t $helperImage -
        if ($LASTEXITCODE -ne 0) { throw "Failed to build $helperImage" }
    }
    $dockerArgs = @(
        "run", "--rm",
        "-v", "${RepoRoot}:/src",
        "-v", "${awsDir}:/root/.aws:ro",
        "-w", "/src",
        $helperImage,
        "python3", "tools/ec2-ami.py"
    ) + $Ec2AmiArgs
    & docker @dockerArgs
    if ($LASTEXITCODE -ne 0) {
        throw "tools/ec2-ami.py failed with exit code $LASTEXITCODE"
    }
}

function Ensure-AwsCli {
    $awsCmd = Get-Command aws -ErrorAction SilentlyContinue
    if (-not $awsCmd) {
        Write-Step "Installing AWS CLI v2 via winget"
        winget install --exact --id Amazon.AWSCLI --accept-source-agreements --accept-package-agreements
        if ($LASTEXITCODE -ne 0) {
            throw "Failed to install Amazon.AWSCLI via winget. Install AWS CLI v2 manually and re-run."
        }
        # Refresh PATH for current PowerShell session
        $awsDefaultPath = "C:\Program Files\Amazon\AWSCLIV2"
        if (Test-Path $awsDefaultPath) {
            $env:PATH = "$awsDefaultPath;$env:PATH"
        }
        $awsCmd = Get-Command aws -ErrorAction SilentlyContinue
        if (-not $awsCmd) {
            throw "AWS CLI installed, but not yet visible on PATH. Open a new PowerShell window and re-run."
        }
    }
    Write-Host "AWS CLI: $(aws --version)"
}

function Ensure-AwsLogin {
    Write-Step "Checking AWS credentials for profile '$Profile' ($Region)"
    $ident = aws sts get-caller-identity --profile $Profile --region $Region --output json 2>$null
    if ($LASTEXITCODE -eq 0 -and $ident) {
        $obj = $ident | ConvertFrom-Json
        Write-Host "Authenticated as $($obj.Arn) (Account $($obj.Account))" -ForegroundColor Green
        return
    }

    # Check if profile exists in ~/.aws/config (try sso login first)
    $configPath = Join-Path $env:USERPROFILE ".aws\config"
    $hasProfile = $false
    if (Test-Path $configPath) {
        $cfgText = Get-Content $configPath -Raw
        if ($cfgText -match "\[profile\s+$([regex]::Escape($Profile))\]") {
            $hasProfile = $true
        }
    }

    if ($hasProfile -and -not $UseAccessKey) {
        Write-Host "Profile '$Profile' exists; launching browser SSO login..." -ForegroundColor Yellow
        aws sso login --profile $Profile
    } elseif ($UseAccessKey) {
        Write-Host "Configuring IAM access-key profile '$Profile'..." -ForegroundColor Yellow
        aws configure --profile $Profile
    } else {
        Write-Host "Profile '$Profile' not found; starting 'aws configure sso --profile $Profile'..." -ForegroundColor Yellow
        Write-Host "(Tip: re-run with -UseAccessKey if you prefer IAM access keys instead of SSO.)" -ForegroundColor DarkGray
        aws configure sso --profile $Profile
    }

    $ident = aws sts get-caller-identity --profile $Profile --region $Region --output json
    if ($LASTEXITCODE -ne 0) {
        throw "AWS authentication failed for profile '$Profile'."
    }
    $obj = $ident | ConvertFrom-Json
    Write-Host "Authenticated as $($obj.Arn) (Account $($obj.Account))" -ForegroundColor Green
}

function Ensure-SerialConsole {
    Write-Step "Checking EC2 Serial Console access in $Region"
    $status = aws ec2 get-serial-console-access-status --profile $Profile --region $Region --query "SerialConsoleAccessEnabled" --output text 2>$null
    if ($status -eq "true") {
        Write-Host "EC2 Serial Console is already enabled." -ForegroundColor Green
    } else {
        Write-Host "Enabling EC2 Serial Console access..." -ForegroundColor Yellow
        aws ec2 enable-serial-console-access --profile $Profile --region $Region | Out-Null
        if ($LASTEXITCODE -ne 0) {
            Write-Warning "Could not enable EC2 Serial Console automatically (you can enable it in EC2 -> Account attributes)."
        } else {
            Write-Host "EC2 Serial Console enabled." -ForegroundColor Green
        }
    }
}

function Ensure-SecurityGroup {
    Write-Step "Ensuring Project=os4 security group (os4-ec2-sg) in $Region"
    $sgName = "os4-ec2-sg"
    $sgId = aws ec2 describe-security-groups --profile $Profile --region $Region `
        --filters "Name=group-name,Values=$sgName" `
        --query "SecurityGroups[0].GroupId" --output text 2>$null
    if (-not $sgId -or $sgId -eq "None") {
        $sgId = aws ec2 create-security-group --profile $Profile --region $Region `
            --group-name $sgName `
            --description "OS 4.0 test instances (scoped to owner IP)" `
            --tag-specifications "ResourceType=security-group,Tags=[{Key=Project,Value=os4},{Key=Name,Value=$sgName}]" `
            --query "GroupId" --output text
        if ($LASTEXITCODE -ne 0) { throw "Failed to create security group $sgName" }
        Write-Host "Created security group: $sgId" -ForegroundColor Green
    } else {
        Write-Host "Reusing existing security group: $sgId" -ForegroundColor Green
    }

    # Authorize TCP 4000 and ICMP from current public IP (/32) only
    try {
        $myIp = (Invoke-RestMethod -Uri "https://checkip.amazonaws.com" -TimeoutSec 5).Trim()
        if ($myIp -match "^\d+\.\d+\.\d+\.\d+$") {
            $cidr = "$myIp/32"
            aws ec2 authorize-security-group-ingress --profile $Profile --region $Region `
                --group-id $sgId --protocol tcp --port 4000 --cidr $cidr 2>$null | Out-Null
            aws ec2 authorize-security-group-ingress --profile $Profile --region $Region `
                --group-id $sgId --protocol icmp --port -1 --cidr $cidr 2>$null | Out-Null
            Write-Host "Allowed TCP/4000 + ICMP from $cidr only." -ForegroundColor Green
        }
    } catch {
        Write-Warning "Could not detect public IP for SG rule; continuing without ingress update."
    }
    return $sgId
}

# ============================================================================
# Main dispatch
# ============================================================================

Require-Docker

if ($DryRun) {
    Write-Step "Building 1 GiB UEFI GPT image (build/ec2-disk.img) in Docker"
    docker run --rm -v "${RepoRoot}:/src" os4 sh -c "cd /src && make image-ec2-gpt && python3 tools/ec2-ami.py upload --dry-run build/ec2-disk.img"
    if ($LASTEXITCODE -ne 0) { throw "Dry-run failed." }
    Write-Host "`nDry-run succeeded! Re-run without -DryRun when ready to deploy to AWS." -ForegroundColor Green
    exit 0
}

Ensure-AwsCli
Ensure-AwsLogin

if ($Cleanup) {
    Write-Step "Cleaning up Project=os4 resources in $Region"
    $cleanupArgs = @("cleanup", "--profile", $Profile, "--region", $Region)
    if ($AllAmis) { $cleanupArgs += "--all-amis" }
    Run-Boto3Container $cleanupArgs
    exit 0
}

if ($Console) {
    Write-Step "Fetching serial console output for $Console ($Region)"
    Run-Boto3Container @("console", "--profile", $Profile, "--region", $Region, $Console)
    exit 0
}

if (-not $InstanceType.StartsWith("t4g.")) {
    throw "Instance type '$InstanceType' refused (DECISIONS.md #152: t4g.* only)."
}

Ensure-SerialConsole
$sgId = Ensure-SecurityGroup

if (-not $AmiId) {
    Write-Step "Building 1 GiB UEFI GPT image (build/ec2-disk.img) in Docker"
    docker run --rm -v "${RepoRoot}:/src" os4 sh -c "cd /src && make image-ec2-gpt"
    if ($LASTEXITCODE -ne 0) { throw "make image-ec2-gpt failed." }

    Write-Step "Uploading non-zero 512 KiB blocks via EBS Direct APIs & registering UEFI AMI"
    $uploadOut = Run-Boto3Container @("upload", "--profile", $Profile, "--region", $Region, "build/ec2-disk.img") | Tee-Object -Variable uploadLines
    $amiMatch = ($uploadLines | Select-String -Pattern "AMI registered:\s+(ami-[0-9a-f]+)").Matches
    if ($amiMatch.Count -gt 0) {
        $AmiId = $amiMatch[0].Groups[1].Value
    } else {
        # Fallback: query latest Project=os4 AMI
        $AmiId = aws ec2 describe-images --profile $Profile --region $Region --owners self `
            --filters "Name=tag:Project,Values=os4" `
            --query "sort_by(Images, &CreationDate)[-1].ImageId" --output text
    }
    if (-not $AmiId -or $AmiId -eq "None") {
        throw "Could not determine registered AMI ID."
    }
    Write-Host "Using AMI: $AmiId" -ForegroundColor Green
}

if ($UploadOnly) {
    Write-Host "`nUpload complete (-UploadOnly specified). Launch later with:" -ForegroundColor Green
    Write-Host "  .\tools\ec2-setup.ps1 -Profile $Profile -Region $Region -AmiId $AmiId"
    exit 0
}

Write-Step "Launching $InstanceType from $AmiId (with ${DataVolumeGb} GiB gp3 data volume)"
Run-Boto3Container @(
    "launch",
    "--profile", $Profile,
    "--region", $Region,
    "--ami", $AmiId,
    "--type", $InstanceType,
    "--data-gb", "$DataVolumeGb",
    "--sg", $sgId
)

Write-Host ""
Write-Host "Remember to clean up when finished (DECISIONS.md #152):" -ForegroundColor Yellow
Write-Host "  .\tools\ec2-setup.ps1 -Profile $Profile -Region $Region -Cleanup" -ForegroundColor Yellow
