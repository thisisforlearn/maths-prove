# Mathlib Librarian — Round 01

Author: Vaibhav · Agent 2 of 7 · Only file written: this summary. No Lean files were edited.

## 1. Is there a 3n+1 / Collatz theorem in Mathlib4?

**No.** Mathlib4 has no Collatz file and no `Collatz` declaration of any kind, so there is
nothing to import. The Google DeepMind `formal-conjectures` corpus records the Collatz
conjecture as a *conjecture* with a proof hole (`sorry`), not as a proved theorem; such a
statement is therefore unusable for our kernel-checked build (and `ci.ps1` rejects `sorry`
anyway). Verified locally: this project's `lake-manifest.json` declares **zero** packages,
`.lake/packages` is empty, and the toolchain is Std-only (`import Std`, Lean v4.36.0).

**No claims are made that Collatz is proved.**

## 2. Std-only Nat lemmas actually used (exact signatures, checked with `lean --stdin`)

| Name | Exact signature |
|---|---|
| `Nat.mod_two_eq_zero_or_one` | `(n : Nat) : n % 2 = 0 ∨ n % 2 = 1` |
| `Nat.div_add_mod` | `(m n : Nat) : n * (m / n) + m % n = m` |
| `Nat.mod_add_div` | `(m k : Nat) : m % k + k * (m / k) = m` |
| `Nat.mul_mod_right` | `(m n : Nat) : m * n % m = 0` |
| `Nat.mul_mod_left` | `(m n : Nat) : m * n % n = 0` |
| `Nat.mul_div_right` | `(n : Nat) {m : Nat} (H : 0 < m) : m * n / m = n` |
| `Nat.add_mod` | `(a b n : Nat) : (a + b) % n = (a % n + b % n) % n` |
| `Nat.lt_pow_self` | `{n a : Nat} (h : 1 < a) : n < a ^ n` |
| `Nat.pow_succ'` | `{m n : Nat} : m ^ n.succ = m * m ^ n` |
| `Nat.succ_eq_add_one` | `(n : Nat) : n.succ = n + 1` |

All ten are available offline under `import Std`; `Nat.mod_add_div`, `Nat.mul_mod_right`,
`Nat.mul_div_right`, `Nat.lt_pow_self`, `Nat.pow_succ'` and `Nat.succ_eq_add_one` are already
used in `Collatz/Parity.lean`, `Collatz/Iteration.lean` and `round_01/prover_{b,c}.lean`.

## 3. Mathlib-only names NOT available offline

Under `import Std` each of the following is an unknown identifier (verified by `#check`):

- `Even` / `Nat.even_iff` — use `n % 2 = 0` or `Nat.mod_two_eq_zero_or_one` instead.
- `Function.iterate` / $f^{[k]}$ — use the project's own `Collatz.orbit` instead.
- `padicValNat` — define a local Std-only `v2` if needed.
- `MeasureTheory` — no filters/measure/density reasoning is available.

Adding Mathlib would require a new lake dependency, which is absent and not downloadable in
this offline harness; it would also break the ~48 s build budget.

## 4. Short natural-language summary

- **Did:** audited Std vs. Mathlib availability: confirmed no Mathlib4 Collatz theorem, checked
  the ten Nat lemma signatures directly in Lean, and confirmed the four Mathlib-only items are
  unavailable offline.
- **Proved:** nothing in Lean; no Lean edits.
- **Failed:** found no importable Collatz result; the DeepMind conjecture entry has a proof hole
  and is unusable. Could not verify the DeepMind corpus online (network lookup returned HTTP 402);
  that point restates the mission spec.
- **Recommend:** keep Std-only, express parity as `% 2`, write any `v2` locally, and leave
  `CollatzConjecture` unasserted.
