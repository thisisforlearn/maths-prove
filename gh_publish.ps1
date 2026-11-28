# Publish the current round to GitHub as Vaibhav. Terse, no narrative.
$ErrorActionPreference = 'Continue'
Set-Location (Split-Path -Parent $MyInvocation.MyCommand.Path)

if (-not (Test-Path '.git')) { git init -b main }
git config user.name 'Vaibhav'
git config user.email 'thisisforlearn@users.noreply.github.com'
$remote = git remote get-url origin 2>$null
if (-not $remote) { git remote add origin 'https://github.com/thisisforlearn/maths-prove.git' }

git add Collatz.lean Collatz ci.ps1 ci_check.lean lakefile.lean lean-toolchain lake-manifest.json README.md STATUS.json ROUND_REPORT.md BLOCKER.md publish.py gh_publish.ps1 round_01
git reset -q -- .lake Collatz.olean hf_upload_stage 2>$null

git commit -m "Round 1: exact Collatz defs, 4 closed subgoals, CI-green, BLOCKER.md with exact goal state"
git push -u origin HEAD:main
