# Round 01 — Vibes Strategist: a non-brute-force proof architecture

**Agent:** Vibes Strategist (agent 1 of 7). **Author of project:** Vaibhav. **Date:** 2026-11-28.
**Single deliverable:** this file. No Lean files were created or modified.

## 0. Status declaration and label key

**The Collatz Conjecture is an open problem. This document does not prove it and does not
claim it is proved.** The target `Collatz.CollatzConjecture : Prop` is a definition, not a
theorem, and must remain so until a kernel-checked argument exists.

**Brute force is not a proof strategy.** `verified_first_1000` is a bounded sanity check.
Checking the first $10^{21}$ integers (the current published computational record) would still
be a finite conjunction and would still prove nothing about $10^{21}+1$. No idea below relies
on extending a finite enumeration to $\forall n$.

Every idea in this document is assigned **exactly one** of these labels:

| Label | Meaning |
|---|---|
| **PROVABLE_NOW** | Follows from lemmas already present in `Collatz.*` (or an elementary induction/`omega` step of comparable difficulty); kernel-checkable within the current build budget. |
| **NEEDS_LEMMA** | A precise, formalizable statement has been identified, but a new lemma is required. The lemma is a well-posed, finite-scope engineering task — no new mathematics is being assumed. |
| **SPECULATIVE** | Requires a mathematical breakthrough, or a known research theorem far outside this harness (Std-only, ~48 s kernel build, no imported analysis/transcendence theory). |
| **LIKELY_FALSE** | Known false, or cannot work in principle for the stated purpose. |

## 1. Inventory: what the existing artifact actually gives us

The repo (`Collatz.lean`, imports `Std` only, Lean v4.36.0) already contains:

- `step`, `orbit`, `ReachesOne n := ∃ k, orbit n k = 1`, `CollatzConjecture := ∀ n > 0, ReachesOne n`.
- Closed forms `step_even`, `step_odd`, positivity `step_pos`/`orbit_pos`, composition `orbit_add`.
- The accelerated two-step identity `step_step_of_odd : step (step n) = (3n+1)/2` for odd `n`.
- The trivial cycle `orbit 1 3 = 1` and its repetitions; `orbit_pow_two`, `reaches_pow_two_double`.
- `no_positive_fixed_point`, `no_positive_two_cycle`, `no_other_three_cycle`,
  `no_positive_four_cycle`; `step_eq_one/two/four` (predecessor classification).
- `verified_first_1000 : verifyRange 1000 250 = true`, kernel-reduced `decide` with raised
  recursion depth, **no axioms at all**, and no `native_decide`.
- Round 01 adds `prover_a.lean`: no positive 5-cycle (same 2^L parity-split technique).

Axiom audit (`round_01/ci/axiom_audit.log`): every theorem depends only on `propext` and/or
`Quot.sound`. `ci.ps1` rejects `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `native_decide`.
So there is no permitted shortcut around the gap in §5.

## 2. Proposed architecture (four layers)

- **Layer A — structural skeleton (PROVABLE_NOW).** Reductions and equivalences that shrink
  the problem without asserting anything new: reduce to odd starts; minimal counterexample is
  odd; the accelerated identity; a *local* one-step decrease criterion; a clean logical
  decomposition of the conjecture into "bounded orbit" + "no nontrivial cycle"; finite
  small-cycle results; finite backward classification. Everything here is already checkable
  or a short `omega` exercise.
- **Layer B — arithmetic machinery (NEEDS_LEMMA).** New but routine formalization work:
  finite parity-word affine composition, 2-adic valuation, the cycle identity
  $2^A = \prod_i (3 + 1/x_i)$ and its inequalities, finite valuation counting. These lemmas
  genuinely strengthen the library and are honest deliverables even though they do not close
  the conjecture.
- **Layer C — research frontier (SPECULATIVE).** Universal descent/finite stopping time,
  full cycle exclusion via continued fractions and linear forms in logarithms, formalizing
  Terras/Tao, 2-adic ergodicity as a guide, the backward-tree conjecture.
- **Layer D — dead ends (LIKELY_FALSE).** Density ⇒ $\forall n$, prefix enumeration,
  scaling case-splits to all lengths, pure parity combinatorics, and a termination-accepted
  witness function without a descent lemma.

## 3. Idea register (every idea has exactly one label)

| ID | Idea | Label | Payoff / Lean-level note |
|---|---|---|---|
| **I1** | Reduce the conjecture to odd starts: if every odd $n>0$ reaches 1 then every $n>0$ reaches 1. | **PROVABLE_NOW** | Repeated `step_even` strips the 2-part. Short induction with `orbit_add`. |
| **I2** | A minimal counterexample (if one exists) must be odd. | **PROVABLE_NOW** | If $n$ is even and `orbit n k ≠ 1` for all `k`, then `orbit (n/2) k ≠ 1` for all `k`; `step_even` + `omega`. |
| **I3** | Accelerated map identity $\mathrm{step}^2(n) = (3n+1)/2$ for odd $n$. | **PROVABLE_NOW** | Already `Collatz.step_step_of_odd`. No new work. |
| **I4** | **Local** decrease: for odd $n>1$, if $4 \mid 3n+1$ then the accelerated value $(3n+1)/4 < n$. | **PROVABLE_NOW** | Express divisibility existentially (`3*n+1 = 4*m`) and close with `omega`; no `v2` needed. |
| **I5** | No positive cycle of step-length 1, 2, 3, 4, 5. | **PROVABLE_NOW** | Present for 1–4; `prover_a.lean` has 5. Each is a $2^L$ parity split + `omega`. |
| **I6** | Logical decomposition: `CollatzConjecture` ⟺ (every positive orbit is eventually periodic) ∧ (the only positive periodic point is in the 1–4–2 cycle). | **PROVABLE_NOW** | The *equivalence* is elementary finite-state reasoning; **both conjuncts remain open**. This is the cleanest statement of the mathematical gap. |
| **I7** | Finite backward closure: complete predecessor classification of 1, 2, 4 and all numbers reaching one of them in ≤ $K$ inverse steps. | **PROVABLE_NOW** | `step_eq_one/two/four` already exist; finite iteration is `decide`-able. |
| **I8** | Affine composition of a *fixed finite* parity word: for any word $w \in \{E,O\}^L$ there are naturals $p,q,c$ with $\mathrm{orbit}(\cdot,L)$ acting as $n \mapsto (3^p n + c)/2^q$ on inputs whose parity word is $w$. | **NEEDS_LEMMA** | Routine induction on a `List Bool` using `step_even`/`step_odd`, but the lemma and the word machinery are not in the repo. |
| **I9** | Cycle identity: for an accelerated cycle with odd terms $x_i$ and $a_i = v_2(3x_i+1)$, $2^A = \prod_i (3 + 1/x_i)$, hence $3^m < 2^A \le 4^m$ and $1.585\ldots < A/m \le 2$. | **NEEDS_LEMMA** | Uses I8; needs `Nat.pow` comparisons and a rationals bridge. Gives a real, checkable modular obstruction. |
| **I10** | 2-adic valuation infrastructure: define `v2 : ℕ → ℕ` and prove $v_2(3n+1) \ge 1$ for odd $n$, plus the factorisation $3n+1 = 2^{v_2(3n+1)} \cdot \text{odd}$. | **NEEDS_LEMMA** | Std-only project: either define by recursion or add a Mathlib import (a project-level decision with a build-cost). |
| **I11** | Finite counting of valuation patterns: over odd residues mod $2^M$, the count with $v_2(3n+1)=a$ is exactly $2^{M-a-1}$ for $1 \le a < M$. | **NEEDS_LEMMA** | Pure finite combinatorics; provable by induction on $M$. Supplies the rigorous finite shadow of the $1/2^a$ heuristic. |
| **I12** | Exclude all $k$-cycles ($k \le 91$: Simons–de Weger, Hercher) and the Eliahou period congruences via continued fractions of $\log 3/\log 2$ / linear forms in logarithms. | **SPECULATIVE** | True mathematics, but formalizing Baker-type estimates and continued fractions is far beyond this harness. At best a conditional/barrier result here. |
| **I13** | **Universal descent lemma:** every odd $n>1$ satisfies $T^j(n) < n$ for some $j\ge1$ ($T$ = accelerated map), i.e. finite stopping time for *all* $n$. | **SPECULATIVE** | Equivalent in strength to the conjecture. Terras/Tao prove it only *almost everywhere*. This is the single missing mathematical idea. |
| **I14** | Formalize Terras' almost-everywhere stopping time or Tao's (2019) almost-bounded-orbit theorem. | **SPECULATIVE** | Requires measure/log-density, CLT or large deviations; research-level formalization. |
| **I15** | Use 2-adic ergodicity / measure-preservation of the shortcut map as a *heuristic guide* for choosing invariants. | **SPECULATIVE** | Inspiration only. Ergodicity is about $\mathbb{Z}_2$-almost all points; it says nothing about the embedded positive integers we care about. |
| **I16** | Backward-Collatz-graph conjecture: the inverse relation applied to 1 generates all positive integers (modulo the 1–4–2 loop). | **SPECULATIVE** | Conjectural and essentially equivalent to the target; the tree property is unproved. |
| **I17** | Density/ergodic arguments (almost all orbits descend) upgraded to a proof for **all** $n$. | **LIKELY_FALSE** | "Almost all" leaves a null set; density methods cannot exclude a sparse exceptional set. This is a category error, not a missing epsilon. |
| **I18** | Extend `verified_first_1000` by enumeration until it covers all $n$. | **LIKELY_FALSE** | No finite prefix proves a $\forall$. Lean has no inference rule from $\forall n \le N$ to $\forall n$. |
| **I19** | Escalate the $2^L$ parity-split cycle proof to every length $L$. | **LIKELY_FALSE** | $2^{68}$ branches already exceed any budget; published cycle bounds need analytic number theory, not more splits. Also misses unbounded orbits. |
| **I20** | Pure parity-sequence combinatorics alone decides the conjecture (every admissible infinite parity word is realized by a positive integer). | **LIKELY_FALSE** | The parity-vector map is a 2-adic isometry: *every* infinite parity word is realized by exactly one 2-adic integer, and almost all 2-adic orbits are acyclic. Positivity/embedding is essential information that parity words discard. |
| **I21** | Write a terminating `collatzSteps : ℕ → ℕ` witness accepted by Lean's termination checker **without** first proving a descent lemma. | **LIKELY_FALSE** | No monotone measure is known; naive measures fail on the $3n+1$ branch. See §5. |

### 3.1 Minimal counterexample / infinite descent (I1, I2, I4, I13, I21)

Assume a counterexample exists and take the least one $n_0$. I2 forces $n_0$ odd. Write the
accelerated odd-to-odd map
$T(n) = (3n+1)/2^{v_2(3n+1)}$. If $v_2(3n+1)\ge 2$ then I4 gives $T(n) < n$, so an odd
minimal counterexample must satisfy $v_2(3n_0+1)=1$, i.e. $n_0 \equiv 3 \pmod 4$; along such
steps the value *increases*: $T(n) = (3n+1)/2 > n$. Hence naive descent on the odd
subsequence is blocked exactly on the residue class $3 \bmod 4$.

The classical repair is to look at `stopping time` (first time the orbit drops below its
start) rather than at a single step. The statement "every $n$ has finite stopping time" is
**equivalent** to the conjecture (I6/I13). It is known almost everywhere (Terras) and in a
much stronger logarithmic-density form (Tao), but the exceptional null set has never been
shown empty. So infinite descent is a beautiful skeleton whose one missing lemma is the whole
open problem. Lean's termination checker makes this concrete: a witness-producing recursive
function needs a strictly decreasing measure, and no such measure is available (I21).

### 3.2 2-adic valuation and modular obstructions (I10, I11, I9, I12)

For odd $n$, $3n+1$ is even, so $a=v_2(3n+1)\ge 1$. The accelerated map compresses one
multiplication by 3 and $a$ divisions by 2. Over odd residues mod $2^M$ the value $a$ follows
a geometric law with weights $2^{-a}$ (I11) — this is a *finite, provable* statement, and it is
the rigorous core of the widely quoted "$3/4$ geometric mean" heuristic. The heuristic itself
assumes independence of parity events and is not a proof.

For cycles, I9 gives the sharp arithmetic obstruction. If $x_0,\dots,x_{m-1}$ are the odd
terms with valuations $a_i$ and $A=\sum a_i$, multiplying the relations
$x_{i+1} = (3x_i+1)/2^{a_i}$ gives, over $\mathbb{Q}$,
$2^A = \prod_i (3 + 1/x_i)$. Since each factor lies in $(3,4]$, we get
$3^m < 2^A \le 4^m$, i.e. $1.585\ldots < A/m \le 2$ and, for the unaccelerated map with
length $L=A+m$, $2.585\ldots < L/m \le 3$. A cycle therefore needs *more than 1.585
halvings per odd step*; parity patterns violating this are excluded by arithmetic alone.
Refining this to "no $k$-cycle for $k\le 91$" needs continued fractions of $\log 3/\log 2$
and linear forms in logarithms (I12) — real results, but a formalization barrier here.

### 3.3 Parity-vector / cycle-length constraints (I8, I9, I20)

For a fixed finite word $w \in \{E,O\}^L$, I8 makes the $L$-fold composition affine:
$n \mapsto (3^p n + c)/2^q$ with $p$ = number of odd entries, $q$ = number of even entries.
A cycle of pattern $w$ must satisfy $n = (3^p n + c)/2^q$, giving
$n = c/(2^q - 3^p)$ and requiring $2^q > 3^p$. This is a genuine, checkable obstruction and
it scales to arbitrary *given* words. What it cannot do is scale to *all* words: there are
$2^L$ words of length $L$, infinitely many admissible infinite words exist in $\mathbb{Z}_2$
(I20), and positivity is extra data that the word does not carry. The case-split proofs I5
are exactly this mechanism at $L\le 5$; I19 is their (impossible) extrapolation.

### 3.4 Accelerated map $(3n+1)/2$ (I3, I4)

The repo already proves the shortcut identity for two original steps (I3). A further useful
strengthening is I4: when $3n+1$ is divisible by 4, three original steps give
$\mathrm{step}^3(n) = (3n+1)/4 < n$ for $n>1$. This is a genuinely checkable descent lemma for
a large congruence class and is the right "PROVABLE_NOW" content to hand to the prover agents.
The complementary class $n\equiv 3 \bmod 4$ is where all the difficulty lives.

### 3.5 Ergodicity / density — inspiration only (I14, I15, I17)

Known facts (used as context, **not** as imported assumptions): Terras proved almost every
$n$ has finite stopping time; Tao proved that for any $f(n)\to\infty$, almost all $n$ (in
logarithmic density) have an orbit dipping below $f(n)$; the shortcut map is measure-preserving
and ergodic on $\mathbb{Z}_2$; Krasikov–Lagarias give $\gg x^{0.84}$ integers $\le x$ reaching 1.
Every one of these is an a.e./density statement. None rules out a counterexample of density
zero, and none is formalized in this repo. Their role here is to suggest *which* statistics
(valuation distribution, parity-word frequencies) are worth formalizing finitely (I11), not
to supply the final argument (I17).

### 3.6 Conditional and barrier results (I6, I9, I12, I18–I21)

The honest conditional statement is I6: proving the conjecture reduces to (a) eventual
periodicity of every orbit and (b) classification of all cycles. Barrier (b) is partly known
but not complete, and (a) is not implied by (b) unless periodicity is established. I9 supplies
a usable necessary condition on any hypothetical cycle; I12 is the (formalization-out-of-reach)
strong version. Conway, and Kurtz–Simon, proved algorithmic undecidability for natural
*generalizations* of the Collatz map, which is a strong warning against expecting any purely
mechanical parity/termination scheme (I20, I21) to settle the specific map without new
arithmetic insight.

## 4. Why the global statement has no known proof

1. **No Lyapunov function.** The odd branch strictly increases ($3n+1>n$), so `step n < n`
   fails on half the state space. Any descent must be non-local: several odd steps must be
   grouped, and whether the group decreases depends on $v_2(3n+1)$, an arithmetic property of
   the *particular* starting value.
2. **The natural descent lemma is open.** "Every orbit eventually drops below its start"
   is equivalent to the conjecture and is proved only almost everywhere (I13). Tao's work is
   the strongest known partial result and explicitly does not close the null set.
3. **Cycle results are incomplete.** Small cycle lengths are excluded, $k$-cycles are excluded
   up to $k=91$, and the best published lower bound on cycle length is around
   $2.2\times 10^{11}$ unaccelerated steps — but a longer cycle, or an unbounded orbit, remains
   possible. Excluding cycles alone would not exclude divergence.
4. **Heuristics assume independence.** The $3/4$ geometric-mean argument treats parity events
   as uncorrelated; there is no proof of the required decorrelation for a *fixed* orbit.
5. **Empirical evidence is finite.** Verification to $\approx 2.36\times 10^{21}$ is impressive
   but logically no stronger than our `verified_first_1000`; Pólya and Mertens are standing
   warnings.
6. **Mechanical approaches have undecidability barriers** for generalized affine maps, so a
   purely combinatorial termination argument cannot be expected to work uniformly.

## 5. The precise Lean-level gap

The target is

```
def ReachesOne (n : ℕ) : Prop := ∃ k, Collatz.orbit n k = 1
def CollatzConjecture : Prop := ∀ n : ℕ, n > 0 → ReachesOne n
```

To prove it we must build a term of type `∀ n, n > 0 → ∃ k, orbit n k = 1`. The witness $k$
must be produced **uniformly from $n$**. Concretely:

1. **`decide` cannot help.** `verified_first_1000` is a *closed* Boolean equality
   `verifyRange 1000 250 = true`, reducible by kernel computation. `CollatzConjecture` is an
   infinite proposition; Lean has no rule turning $\forall n \le 1000,\,P n$ into $\forall n, P n$.
2. **No accepted witness function exists.** The natural candidate recurses on `step`. For odd
   $n$ the recursive call is on $3n+1 > n$, so it is not structurally smaller. `termination_by n`
   fails (not even monotone); any other measure needs a proof that the orbit decreases in that
   measure — which is exactly the open stopping-time lemma (I13). Without a termination proof,
   Lean refuses to define `collatzSteps : ℕ → ℕ`, so there is no function from which to build
   `fun n hn => ⟨collatzSteps n, ...⟩`.
3. **The cycle/boundedness decomposition does not close it.** Even after I6, both conjuncts
   are $\forall$-statements over an infinite type; finite case splits (I5) cover only lengths
   $\le 5$ and cannot be inductively extended.
4. **Infrastructure gap.** The project imports only `Std`. Mathlib's `Nat.factorization`,
   `padicValNat`, `Real.log`, filters and measure theory are unavailable. Formalizing I9–I14
   needs either a deliberate Mathlib import or reimplementation (I10, I11).
5. **No shortcut is legal.** `ci.ps1` rejects `sorry`, `admit`, `axiom`, `unsafe`, `opaque`,
   and `native_decide`, and the axiom audit requires every theorem to depend only on
   `propext`/`Quot.sound`. So the gap cannot be papered over by a trusted oracle.

**One-line version:** the gap is not typechecking; it is the absence of a uniform,
well-founded decreasing measure producing the existential witness $k(n)$ — equivalently, the
absence of a proof of finite stopping time for every $n$.

## 6. Recommended next steps (prioritized, honest deliverables)

1. **Land I1/I2/I4** as small kernel-checked lemmas in an isolated file: reduction to odd
   starts, minimality ⇒ odd, and $\mathrm{step}^3(n) = (3n+1)/4 < n$ for odd $n>1$ with
   $4 \mid 3n+1$. These are real, checkable strengthenings.
2. **Land I8 + I9** (affine composition and the cycle obstruction $3^m < 2^A \le 4^m$).
   This turns the informal parity-vector argument into a reusable Lean theorem and would let
   us derive, for example, that any hypothetical cycle of step-length $L$ has
   $L/m > 2.585\ldots$.
3. **Decide the I10 infrastructure question** (local `v2` vs. Mathlib import) before
   attempting I11; keep build time and the axiom audit green.
4. **Keep `CollatzConjecture` unasserted.** Never promote any SPECULATIVE or LIKELY_FALSE item
   into a theorem; if a conditional result is wanted, state the hypothesis explicitly as a
   separate `Prop` and prove the implication only.
5. **Do not spend round budget on I17–I21.** They are dead ends for the full statement;
   enumerate only as bounded sanity checks, never as an argument.

## 7. Short natural-language summary

- **What I did:** inventoried the existing Lean artifact and CI gates, and designed a
  four-layer, non-brute-force proof architecture with a 21-item idea register, each item
  labeled exactly one of PROVABLE_NOW / NEEDS_LEMMA / SPECULATIVE / LIKELY_FALSE. I wrote only
  this summary file.
- **What I proved:** nothing new in Lean — I made no Lean edits. I identified which pieces are
  already kernel-checked (small cycles ≤ 5, accelerated identity, powers of two, finite check)
  and which short lemmas are immediately provable (odd reduction, minimality ⇒ odd, the
  $(3n+1)/4 < n$ descent criterion).
- **What I failed to prove:** the conjecture itself, and the universal descent/finite
  stopping-time lemma it is equivalent to. The precise Lean gap is the missing uniform
  well-founded witness-producing recursion for $\exists k,\,\mathrm{orbit}\, n\, k = 1$;
  the mathematical gap is that no Lyapunov/decrease argument covers the $n \equiv 3 \pmod 4$
  branch, and all known density/cycle results are partial. I also did not formalize anything —
  that is deliberately left to the prover agents.
- **What I recommend next:** first formalize I1/I2/I4, then I8/I9 (affine composition + the
  $2^A = \prod(3+1/x_i)$ cycle obstruction), settle the `v2` infrastructure question, and keep
  the conjecture explicitly unasserted. Avoid enumeration-extension and density⇒∀ strategies.
