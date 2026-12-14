<#
.SYNOPSIS
    One-click Lean 4.36.0 pure-kernel verification & strict axiom audit
    for BOTH CertBarC7WorldRecord.lean (Primal) and CertQ24OptimalityDual.lean (Dual).

.DESCRIPTION
    Verifies that both Lean 4 files compile cleanly (exit code 0, zero errors)
    and that NO forbidden axioms appear in `#print axioms` output:
      - ZERO `sorryAx`
      - ZERO `Classical.choice`
      - ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`
#>

$ErrorActionPreference = 'Stop'
$LeanDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$Files = @('CertBarC7WorldRecord.lean', 'CertQ24OptimalityDual.lean')

$NativeLean = Get-Command lean -ErrorAction SilentlyContinue
$WslLeanBin = '/mnt/d/AutoDS/.elan-wsl/toolchains/leanprover--lean4---v4.36.0/bin/lean'

function Convert-ToWslPath([string]$WinPath) {
    $full = (Resolve-Path $WinPath).Path
    $drive = $full.Substring(0, 1).ToLower()
    $rest = $full.Substring(2).Replace('\', '/')
    return "/mnt/$drive$rest"
}

foreach ($f in $Files) {
    $winFile = Join-Path $LeanDir $f
    Write-Host "============================================================" -ForegroundColor Cyan
    Write-Host "Verifying: $f" -ForegroundColor Cyan
    Write-Host "============================================================" -ForegroundColor Cyan

    $prevEap = $ErrorActionPreference
    $ErrorActionPreference = 'Continue'
    if ($NativeLean) {
        $out = & $NativeLean.Source $winFile 2>&1
        $code = $LASTEXITCODE
    } else {
        $wslFile = Convert-ToWslPath $winFile
        $out = & wsl -d Ubuntu -- $WslLeanBin $wslFile 2>&1
        $code = $LASTEXITCODE
    }
    $ErrorActionPreference = $prevEap

    $cleanLines = $out | ForEach-Object { $_.ToString() } | Where-Object { $_ -notmatch 'w\s*s\s*l\s*:' }
    $text = ($cleanLines -join "`n")
    Write-Host $text

    if ($code -ne 0) {
        throw "Lean verification FAILED on $f with exit code $code"
    }
    foreach ($forbidden in @('sorryAx', 'Classical.choice', 'Lean.ofReduceBool', 'Lean.trustCompiler')) {
        if ($text -match [regex]::Escape($forbidden)) {
            throw "FORBIDDEN AXIOM '$forbidden' detected in $f!"
        }
    }
    Write-Host "[PASS] $f verified cleanly (ZERO sorryAx, ZERO Classical.choice, ZERO Lean.ofReduceBool)." -ForegroundColor Green
}

Write-Host "`nALL LEAN 4.36.0 PRIMAL + DUAL CERTIFICATES PASSED STRICT AUDIT!" -ForegroundColor Green
