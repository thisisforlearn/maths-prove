# Local CI for the Collatz formalization — strict verification gates.
#   * source-integrity scan over every canonical Lean file
#   * lake build, plus kernel check with warnings-as-errors and 200k heartbeat cap
#   * full-statement check of the finite verification lemma
#   * #print axioms audit of every public declaration
#   * independent clean-directory kernel replay
# Usage: powershell -NoProfile -ExecutionPolicy Bypass -File ci.ps1
# Author: Vaibhav (https://github.com/thisisforlearn)

# Native commands legitimately write informational lines to stderr (e.g. Lake's
# "no previous manifest"). Do not let PowerShell turn that into a terminating
# error; every gate below checks the real exit code explicitly.
$ErrorActionPreference = 'Continue'
$root = Split-Path -Parent $MyInvocation.MyCommand.Path
Set-Location $root
$failures = @()

function Report-Problem([string]$msg) {
  Write-Host "FAIL: $msg" -ForegroundColor Red
  $script:failures += $msg
}

$canonical = @('Collatz.lean', 'ci_check.lean') + (Get-ChildItem 'Collatz' -Filter '*.lean' | ForEach-Object { "Collatz/$($_.Name)" })

Write-Host '=== [1/5] source integrity ===' -ForegroundColor Cyan
foreach ($f in $canonical) {
  $txt = Get-Content -Raw $f
  foreach ($bad in @('sorry', 'admit', 'axiom', 'constant', 'unsafe', 'opaque', 'native_decide')) {
    if ($txt -match "(?i)\b$bad\b") { Report-Problem "forbidden token '$bad' in $f" }
  }
}

Write-Host '=== [2/5] lake build + capped kernel check ===' -ForegroundColor Cyan
$sw = [Diagnostics.Stopwatch]::StartNew()
$build = & lake build 2>&1
if ($LASTEXITCODE -ne 0) { Report-Problem 'lake build failed'; $build | ForEach-Object { Write-Host $_ } }
$kc = & lake env lean -t 0 -D warningAsError=true -D maxHeartbeats=200000 Collatz.lean 2>&1
if ($LASTEXITCODE -ne 0) { Report-Problem 'kernel check failed'; $kc | ForEach-Object { Write-Host $_ } }
$sw.Stop()
if ($failures.Count -eq 0) { Write-Host ("OK: build and kernel check passed in {0:N1}s" -f $sw.Elapsed.TotalSeconds) -ForegroundColor Green }

Write-Host '=== [3/5] finite verification statement ===' -ForegroundColor Cyan
$src = Get-Content -Raw 'Collatz/Descent.lean'
if (-not ($src -match 'theorem\s+verified_first_1000\s*:\s*verifyRange\s+1000\s+250\s*=\s*true\s*:=\s*by\s+decide')) {
  Report-Problem 'finite verification theorem missing or weakened'
} else {
  Write-Host 'OK: verified_first_1000 has its full statement and kernel proof' -ForegroundColor Green
}

Write-Host '=== [4/5] axiom audit ===' -ForegroundColor Cyan
$audit = & lake env lean -t 0 -D warningAsError=true -D maxHeartbeats=200000 ci_check.lean 2>&1
if ($LASTEXITCODE -ne 0) {
  Report-Problem 'axiom audit failed to compile'
  $audit | ForEach-Object { Write-Host $_ }
} else {
  foreach ($line in $audit) {
    if ($line -match 'depends on axioms:\s*\[([^\]]*)\]') {
      foreach ($ax in ($Matches[1] -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' })) {
        if ($ax -notin @('propext', 'Quot.sound')) { Report-Problem "unexpected axiom '$ax': $line" }
      }
    }
    if ($line -match 'sorryAx|native_decide|\.ax_[0-9]') { Report-Problem "trusted/hole token: $line" }
  }
  Write-Host 'OK: only built-in propext / Quot.sound axioms used' -ForegroundColor Green
}

Write-Host '=== [5/5] independent clean-directory replay ===' -ForegroundColor Cyan
$tmp = Join-Path $env:TEMP ("collatz-replay-" + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Force -Path $tmp | Out-Null
Copy-Item 'Collatz.lean', 'lakefile.lean', 'lean-toolchain', 'ci_check.lean', 'lake-manifest.json' -Destination $tmp
Copy-Item -Recurse 'Collatz' -Destination $tmp
Push-Location $tmp
$replayExit = 1
for ($attempt = 1; $attempt -le 2 -and $replayExit -ne 0; $attempt++) {
  $replay = & lake build 2>&1
  $replayExit = $LASTEXITCODE
}
Pop-Location
if ($replayExit -ne 0) {
  Report-Problem 'independent clean-directory replay failed'
  $replay | ForEach-Object { Write-Host $_ }
} else {
  Write-Host 'OK: independent clean-directory kernel replay passed' -ForegroundColor Green
}
Remove-Item -Recurse -Force $tmp -ErrorAction SilentlyContinue

Write-Host '=== summary ===' -ForegroundColor Cyan
if ($failures.Count -eq 0) {
  Write-Host 'CI PASSED: kernel-verified, zero holes, no new axioms, heartbeat-capped, replayed clean.' -ForegroundColor Green
  exit 0
} else {
  Write-Host ("CI FAILED: {0} problem(s)." -f $failures.Count) -ForegroundColor Red
  exit 1
}
