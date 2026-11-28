# 02 — Axiom Audit (Round 1)

**Auditor:** Axiom Auditor (2 of 4), independent of the round team. **Author of project:** Vaibhav.
**Date:** 2026-11-28. **Files modified:** none (this report only).

## Verdict: ACCEPT

## Defects: 0

## Scope

9 canonical files: `Collatz.lean`, `Collatz/{Conditional,Cycles,Definitions,Descent,Iteration,Main,Parity}.lean`, `ci_check.lean`. All 35 declarations defined in the canonical modules are printed by `ci_check.lean` (35 `#print axioms` commands at lines 14–48); coverage is complete.

---

## Audit 1 — banned-token scan (word-boundary)

Command:
```
rg -n -w "sorry|admit|axiom|constant|unsafe|opaque|native_decide" Collatz.lean Collatz ci_check.lean; "EXITCODE=$LASTEXITCODE"
```
Output (byte-exact):
```
EXITCODE=1
```
`rg` exit 1 = no lines selected. No banned token occurs in any canonical `.lean` file.

Case-insensitive substring cross-check (catches partial/embedded occurrences):

Command:
```
rg -n -i -e sorry -e admit -e axiom -e constant -e unsafe -e opaque -e native_decide Collatz.lean Collatz ci_check.lean; "EXITCODE=$LASTEXITCODE"
```
Output (byte-exact):
```
ci_check.lean:14:#print axioms Collatz.step
ci_check.lean:15:#print axioms Collatz.orbit
ci_check.lean:16:#print axioms Collatz.step_zero
ci_check.lean:17:#print axioms Collatz.step_one
ci_check.lean:18:#print axioms Collatz.step_two
ci_check.lean:19:#print axioms Collatz.step_four
ci_check.lean:20:#print axioms Collatz.orbit_zero
ci_check.lean:21:#print axioms Collatz.step_even
ci_check.lean:22:#print axioms Collatz.step_odd
ci_check.lean:23:#print axioms Collatz.step_pos
ci_check.lean:24:#print axioms Collatz.orbit_pos
ci_check.lean:25:#print axioms Collatz.step_step_of_odd
ci_check.lean:26:#print axioms Collatz.orbit_add
ci_check.lean:27:#print axioms Collatz.orbit_three_one
ci_check.lean:28:#print axioms Collatz.orbit_one_cycle
ci_check.lean:29:#print axioms Collatz.no_positive_fixed_point
ci_check.lean:30:#print axioms Collatz.step_eq_one
ci_check.lean:31:#print axioms Collatz.step_eq_two
ci_check.lean:32:#print axioms Collatz.step_eq_four
ci_check.lean:33:#print axioms Collatz.no_positive_two_cycle
ci_check.lean:34:#print axioms Collatz.no_other_three_cycle
ci_check.lean:35:#print axioms Collatz.no_positive_four_cycle
ci_check.lean:36:#print axioms Collatz.no_positive_five_cycle
ci_check.lean:37:#print axioms Collatz.reaches_one_unbounded
ci_check.lean:38:#print axioms Collatz.collatz_conditional
ci_check.lean:39:#print axioms Collatz.odd_three_add_one_even
ci_check.lean:40:#print axioms Collatz.two_dvd_three_add_one
ci_check.lean:41:#print axioms Collatz.step_pow_two_succ
ci_check.lean:42:#print axioms Collatz.orbit_pow_two
ci_check.lean:43:#print axioms Collatz.reaches_pow_two_double
ci_check.lean:44:#print axioms Collatz.ReachesOne
ci_check.lean:45:#print axioms Collatz.CollatzConjecture
ci_check.lean:46:#print axioms Collatz.reachesOneWithin
ci_check.lean:47:#print axioms Collatz.verifyRange
ci_check.lean:48:#print axioms Collatz.verified_first_1000
EXITCODE=0
```
Every hit is the plural English word `axioms` inside an audit `#print axioms` command (or the header comment describing it). There is no declaration keyword `axiom`, and no `sorry`, `admit`, `constant`, `unsafe`, `opaque`, or `native_decide` anywhere in the canonical sources. Cross-check against declaration keywords found exactly 35 declarations, matching the 35 audited names one-for-one.

---

## Audit 2 — kernel `#print axioms`

Command:
```
lake env lean -t 0 -D maxHeartbeats=200000 ci_check.lean
```
Output (byte-exact, stdout+stderr merged; Lean 4.36.0):
```
Collatz.CollatzConjecture : Prop
Collatz.ReachesOne (n : ℕ) : Prop
Collatz.step (n : ℕ) : ℕ
Collatz.orbit (n : ℕ) : ℕ → ℕ
'Collatz.step' does not depend on any axioms
'Collatz.orbit' does not depend on any axioms
'Collatz.step_zero' does not depend on any axioms
'Collatz.step_one' does not depend on any axioms
'Collatz.step_two' does not depend on any axioms
'Collatz.step_four' does not depend on any axioms
'Collatz.orbit_zero' does not depend on any axioms
'Collatz.step_even' depends on axioms: [propext]
'Collatz.step_odd' depends on axioms: [propext, Quot.sound]
'Collatz.step_pos' depends on axioms: [propext, Quot.sound]
'Collatz.orbit_pos' depends on axioms: [propext, Quot.sound]
'Collatz.step_step_of_odd' depends on axioms: [propext, Quot.sound]
'Collatz.orbit_add' depends on axioms: [propext]
'Collatz.orbit_three_one' does not depend on any axioms
'Collatz.orbit_one_cycle' depends on axioms: [propext]
'Collatz.no_positive_fixed_point' depends on axioms: [propext, Quot.sound]
'Collatz.step_eq_one' depends on axioms: [propext, Quot.sound]
'Collatz.step_eq_two' depends on axioms: [propext, Quot.sound]
'Collatz.step_eq_four' depends on axioms: [propext, Quot.sound]
'Collatz.no_positive_two_cycle' depends on axioms: [propext, Quot.sound]
'Collatz.no_other_three_cycle' depends on axioms: [propext, Quot.sound]
'Collatz.no_positive_four_cycle' depends on axioms: [propext, Quot.sound]
'Collatz.no_positive_five_cycle' depends on axioms: [propext, Quot.sound]
'Collatz.reaches_one_unbounded' depends on axioms: [propext, Quot.sound]
'Collatz.collatz_conditional' depends on axioms: [propext, Quot.sound]
'Collatz.odd_three_add_one_even' depends on axioms: [propext, Quot.sound]
'Collatz.two_dvd_three_add_one' depends on axioms: [propext, Quot.sound]
'Collatz.step_pow_two_succ' depends on axioms: [propext]
'Collatz.orbit_pow_two' depends on axioms: [propext, Quot.sound]
'Collatz.reaches_pow_two_double' depends on axioms: [propext, Quot.sound]
'Collatz.ReachesOne' does not depend on any axioms
'Collatz.CollatzConjecture' does not depend on any axioms
'Collatz.reachesOneWithin' does not depend on any axioms
'Collatz.verifyRange' does not depend on any axioms
'Collatz.verified_first_1000' does not depend on any axioms

```
Exit status 0; no warnings or errors. `-t 0` forces full kernel re-check of all imported modules.

---

## Audit 3 — machine parse of every `#print axioms` line

Command:
```
$lines = lake env lean -t 0 -D maxHeartbeats=200000 ci_check.lean 2>&1 | Select-String -Pattern "does not depend on any axioms|depends on axioms:"; $bad=@(); $dep=0; $none=0; foreach($l in $lines){ $s=$l.Line; if($s -match "depends on axioms: \[(.*)\]"){ $dep++; $set=$Matches[1]; foreach($a in ($set -split ', ')){ if($a -notin @('propext','Quot.sound')){ $bad += "$s => unexpected:$a" } } } elseif($s -match "does not depend on any axioms"){ $none++ } else { $bad += "UNPARSED: $s" } }; "axiom_lines=$($lines.Count) with_axioms=$dep none=$none violations=$($bad.Count)"; $bad; if($lines.Count -ne 35){ "COUNT_MISMATCH expected 35" }
```
Output (byte-exact):
```
axiom_lines=35 with_axioms=22 none=13 violations=0
```

All 35 printed declarations parsed; every axiom set is a subset of `{propext, Quot.sound}` (22 nonempty sets, 13 empty), with zero violations. In particular `Collatz.verified_first_1000` — the kernel-checked bounded computation — depends on **no axioms at all**, therefore no `native_decide`/trusted oracle is smuggled in.

## Note (non-defect)

One intermediate capture that re-assigned the command output through a PowerShell `2>&1` variable produced a transient `failed to read file ... Std/Data/DHashMap/Lemmas.olean` message. The file exists (1,885,608 bytes) and the exact mandated command above was re-run cleanly and reproducibly (3/3). Not counted as a defect.

**Conclusion:** axiom hygiene is clean. This verdict concerns assumptions only; it does not assert that `CollatzConjecture` has been proved (see `BLOCKER_REPORT.md`).
