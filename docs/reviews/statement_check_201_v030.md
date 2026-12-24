# Proof-Blind Statement Check: Erdős #201(ii) v0.3.0 (42 Compared Theorems)

> *Note (publication copy): local staging paths and internal model/worker labels were removed from the header before archiving this report. All digests, back-translations, audits, observations, and the verdict are preserved verbatim.*

- **Date:** 2026-12-23
- **Reviewer:** Independent cross-family proof-blind statement reviewer (Gemini family)
- **Blindness compliance:** Strictly observed. Read ONLY the staged challenge/upstream inputs (`Challenge.lean`, `comparator.json`, `UPSTREAM_201.lean`, `UPSTREAM_AP_BASIC.lean`, `UPSTREAM_COMMIT.txt`). Did NOT read `Solution.lean`, any `Erdos201/*.lean` proof file, `claim.md`, `proof.md`, gate logs, or author commits.
- **Staged input digests (SHA-256):**
  - `Challenge.lean` (v1 review snapshot, prior to docstring-only edits in v2): `520df9be2334072d998f147d7efe4ae55a1239e8f077080d64ea0f6011b35dae` (326 lines)
  - `comparator.json`: `f1cd64f6d58353425f46de759e9ea6532b2ef291fdd054e126bfa770d373c225` (53 lines)
  - `UPSTREAM_201.lean`: `87315eeb4cb561847024019428a65cec6968863f7f0f5e024924f7b5cc4c3126` (385 lines)
  - `UPSTREAM_AP_BASIC.lean`: `def47ca6e921c684f5b90fab64aee3eda43b04b0b82bc5ae510207ebb1262a94` (255 lines)
  - `UPSTREAM_COMMIT.txt`: `2a564d68700ad12049b5678fbd870b733214528e72391ff2e3f3ab98b50e54ab` (22 lines)
- **Pinned upstream commit:** `google-deepmind/formal-conjectures` @ `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (both upstream SHA-256 digests match `UPSTREAM_COMMIT.txt`).
- **Verdict:** **MATCH / NON-VACUOUS**

---

## Executive Summary

- **Definitions audited:** 19 / 19 verified (6 upstream-copied definitions match pinned upstream byte-for-byte; 13 local definitions are mathematically faithful and free of truncation/junk-value traps).
- **Theorems audited:** **42 / 42 verified**, **0 flagged as blocking**, **3 minor non-blocking docstring observations** (`L192–194`, `L222–225`, `L162–166`, subsequently addressed in the v2 packet with 0 code diffs).
- **`comparator.json`:** Exact 42 / 42 match in theorem names (`Erdos201.*`) and declaration order, `challenge_module = "Challenge"`, `solution_module = "Solution"`, and `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]` only.
- **Open-problem scoping:** The module docstring (`L26–56`) explicitly states that open conjectures `erdos_201.parts.i` and `erdos_201.parts.ii` are **not** claimed; all 42 theorems are uniform lower bounds, structural theorems on finite integer hosts, or finite kernel-decided values/counterexamples.

---

## 1. Word-for-Word Upstream Fidelity Audit

All six upstream-facing definitions in `Challenge.lean` (`L62–82`) were compared character-for-character against pinned `UPSTREAM_AP_BASIC.lean` and `UPSTREAM_201.lean` (`ecc6eb8fff91580c0a16ad135adae1d1323b2c35`):

| Definition | `Challenge.lean` | Upstream Source | Match |
|---|---|---|---|
| `Set.IsAPOfLengthWith` | `L62–64` | `UPSTREAM_AP_BASIC.lean` `L34, L42–43` | Exact byte match |
| `Set.IsAPOfLength` | `L65–66` | `UPSTREAM_AP_BASIC.lean` `L118–119` | Exact byte match |
| `Set.IsAPOfLengthFree` | `L67–68` | `UPSTREAM_AP_BASIC.lean` `L191–192` | Exact byte match |
| `Finset.maxAPFreeCard` | `L69–71` | `UPSTREAM_AP_BASIC.lean` `L253–255` | Exact byte match |
| `Erdos201.R` | `L75–77` | `UPSTREAM_201.lean` `L34–36` | Exact byte match |
| `Erdos201.G` | `L79–82` | `UPSTREAM_201.lean` `L38–41` | Exact byte match |

Additional upstream alignment checks:
- **3-AP-free predicate equivalence:** `Challenge.lean` imports `Mathlib.Combinatorics.Additive.AP.Three.Defs` (`L18`) and uses Mathlib's `ThreeAPFree` in `reduced` (`L108`), `two_sided_parity` (`L218`), and `reduced_form` (`L238`). `UPSTREAM_201.lean` proves `isAPOfLengthFree_three_iff` (`L125–146`): `s.IsAPOfLengthFree 3 ↔ ThreeAPFree s` for all `s : Set ℤ`, so the two 3-AP-free notions are provably equivalent.
- **Direct upstream theorem matches:**
  - `G_three_five` (`L266`), `R_three_five` (`L270`), `G_three_fourteen_le` (`L290`), and `R_three_fourteen` (`L294`) have identical Lean types to `UPSTREAM_201.lean`'s `erdos_201.variants.G_three_five` (`L273`), `R_three_five` (`L284`), `G_three_fourteen` (`L332`), and `R_three_fourteen` (`L313`).
  - `deficient_sizes` (`L306`) includes `Deficient 5`, which unfolds to `G 3 5 < R 3 5`, matching `erdos_201.variants.strict_inequality` (`UPSTREAM_201.lean` `L290`).
- **Uniform/elementary bounds (`L114`, `L118`):** Stated directly in terms of upstream `Erdos201.R` and `Erdos201.G` via exact natural-number cross-multiplication (`1242209 * R 3 N ≤ 5120000 * G 3 N` and `31 * R 3 N ≤ 128 * G 3 N`), avoiding real division by `G 3 0 = 0` at `N = 0` and providing explicit `k = 3` uniform constants for `erdos_201.variants.comparison` (`UPSTREAM_201.lean` `L267`) without overclaiming `erdos_201.parts.ii`.

---

## 2. Back-Translation of All 19 Definitions in `Challenge.lean`

1. **`Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α)` (`L63–64`):** In an additive commutative monoid `α`, `s` is an arithmetic progression of length `l` with first term `a` and step `d` iff `ENat.card s = l` and `s = {a + n • d | n : ℕ, n < l}`. (Forces distinct terms when `l` is finite, ruling out `d = 0` for `l ≥ 2`.)
2. **`Set.IsAPOfLength (s : Set α) (l : ℕ∞)` (`L65–66`):** There exist `a, d : α` such that `s.IsAPOfLengthWith l a d`.
3. **`Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞)` (`L67–68`):** Every subset `t ⊆ s` that is an AP of length `l` satisfies `l ≤ 1` (so for `l = 3`, `s` contains no 3-element AP).
4. **`Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ` (`L69–71`):** Maximum cardinality of a subset `t ⊆ s` whose coercion `(t : Set α)` satisfies `IsAPOfLengthFree k` (denoted `f(A)` when `k = 3`). Always well-defined since `∅` is included.
5. **`Erdos201.R (k N : ℕ) : ℕ` (`L76–77`):** Maximum size of a `k`-AP-free subset of the integer interval `{1, …, N}` (`Finset.Icc (1 : ℤ) N`, empty when `N = 0`).
6. **`Erdos201.G (k N : ℕ) : ℕ` (`L81–82`):** `sInf` in `ℕ` of `{m | ∃ s : Finset ℤ, |s| = N ∧ s.maxAPFreeCard k = m}`, the sharp worst-case `k`-AP-free subset size guarantee over all `N`-element sets of integers. Nonempty via `{1, …, N}`.
7. **`Erdos201.M (a : ℕ) : ℕ` (`L85`):** `sSup` in `ℕ` of `{n | ∃ A : Finset ℤ, |A| = n ∧ f(A) ≤ a}`, the largest cardinality of a finite integer host of level at most `a`. Nonempty (`0` via `∅`) and bounded above by `a(a+1)/2` (`quadratic_bound`), so `Nat.sSup` attains the true maximum and never falls back to a junk value.
8. **`Erdos201.lag (A : Finset ℤ) : ℤ` (`L86`):** `(R 3 |A| : ℤ) - (f(A) : ℤ)` computed in `ℤ` (can be negative, zero, or positive; no `ℕ`-subtraction truncation).
9. **`Erdos201.Deficient (N : ℕ) : Prop` (`L87`):** `G 3 N < R 3 N`, i.e., some `N`-element integer host has strictly smaller maximum 3-AP-free subset than `{1, …, N}`.
10. **`Erdos201.FarShift (A B : Finset ℤ) (t : ℤ) : Prop` (`L88–90`):** There exist `a₀, a₁, b₀, b₁ ∈ ℤ` bounding `A ⊆ [a₀, a₁]` and `B ⊆ [b₀, b₁]` such that `2 a₁ - a₀ < t + b₀` and `a₁ + (b₁ - b₀) < t + b₀`. When `A, B ≠ ∅`, this strictly separates `A` from `B + t` (`a₁ < t + b₀`) and makes the gap `(t + b₀) - a₁` exceed both diameters `a₁ - a₀` and `b₁ - b₀`, forbidding any 3-AP bridging `A` and `B + t`. When `A = ∅` or `B = ∅`, bounding endpoints can always be chosen vacuously and all downstream direct-sum identities still hold.
11. **`Erdos201.defect (N M : ℕ) : ℤ` (`L91`):** `(R 3 N : ℤ) + (R 3 M : ℤ) - (R 3 (N + M) : ℤ)` in `ℤ` (no truncation).
12. **`Erdos201.crossLoss (A B : Finset ℤ) (t : ℤ) : ℤ` (`L92–94`):** `(f(A) + f(B) : ℤ) - (f(A ∪ (B + t)) : ℤ)` in `ℤ` (no truncation).
13. **`Erdos201.overlapLoss (A B : Finset ℤ) (t : ℤ) : ℤ` (`L95–96`):** `(R 3 (|A| + |B|) : ℤ) - (R 3 |A ∪ (B + t)| : ℤ)` in `ℤ` (no truncation).
14. **`Erdos201.Admissible (M : ℤ) (T : Finset ℤ) : Prop` (`L97–98`):** For all `r₁, r₂, r₃ ∈ T`, `r₁ + r₃ ≡ 2 r₂ (mod M)` implies `r₁ = r₂ = r₃`. (Forbids both non-constant 3-APs modulo `M` and distinct elements of `T` congruent modulo `M`.)
15. **`Erdos201.ResidueUnion (M : ℤ) (T : Finset ℤ) (A : ℤ → Finset ℤ) : Finset ℤ` (`L99–100`):** `⋃_{r ∈ T} (M · A(r) + r)`.
16. **`Erdos201.lift (M : ℤ) (T A : Finset ℤ) : Finset ℤ` (`L101–102`):** `⋃_{r ∈ T} (M · A + r)` (specialization of `ResidueUnion` with constant block `A`).
17. **`Erdos201.Avoids (S W : Finset ℤ) : Prop` (`L103–105`):** (1) No pair `x < z` in `W` sums to any `y ∈ S` (forbids `(2x, y, 2z)` even-odd-even 3-APs), and (2) for no distinct `c, c' ∈ S` with `4 ∣ (c + c')` does `(c + c') / 4` lie in `W` (forbids `(c, 2w, c')` odd-even-odd 3-APs). Exact for all `S, W ⊂ ℤ` (including negative integers) whenever elements of `S` are odd.
18. **`Erdos201.reduced (V S : Finset ℤ) : ℕ` (`L106–108`):** Maximum size of a 3-AP-free subset `W ⊆ V` satisfying `Avoids S W`. Always nonempty since `W = ∅` qualifies.
19. **`Erdos201.ParityOk (WA WB : Finset ℤ) : Prop` (`L109–111`):** (1) For all `x < z` in `WA` and `y ∈ WB`, `x + z ≠ 2y + 1`, and (2) for all `y < y'` in `WB` and `x ∈ WA`, `y + y' + 1 ≠ 2x`. Exact necessary and sufficient condition for no 3-AP to span `2·WA` and `2·WB + 1`.

---

## 3. Back-Translation & Verification of All 42 Theorems

| # | Line | Theorem | Plain-English Back-Translation & Audit | Status |
|---|---|---|---|---|
| 1 | `L114` | `uniform` | For all `N : ℕ`, `1242209 · R_3(N) ≤ 5120000 · G_3(N)` (`G_3(N) ≥ 0.2426189… · R_3(N)`). Exact cross-multiplied form; holds at `N = 0, 1`. | Verified |
| 2 | `L118` | `elementary` | For all `N : ℕ`, `31 · R_3(N) ≤ 128 · G_3(N)` (`G_3(N) ≥ (31/128) · R_3(N)`). Exact cross-multiplied form. | Verified |
| 3 | `L122` | `affine_invariance` | For all finite `A ⊂ ℤ` and `k, b ∈ ℤ` with `k ≠ 0`, `f(k·A + b) = f(A)`. Hypothesis `k ≠ 0` properly excludes degenerate dilation; handles `k < 0` and `A = ∅`. | Verified |
| 4 | `L127` | `quadratic_bound` | For all finite `A ⊂ ℤ`, `2|A| ≤ f(A)(f(A) + 1)`. Tight at `|A| ∈ {0, 1, 3}`; avoids division. | Verified |
| 5 | `L132` | `M_le` | For all `a : ℕ`, `M(a) ≤ a(a + 1)/2`. Exact `ℕ`-division since `a(a + 1)` is even; tight at `a ∈ {0, 1, 2}`. | Verified |
| 6 | `L136` | `G_le_iff_M` | For all `N, a : ℕ`, `G_3(N) ≤ a ↔ N ≤ M(a)`. Exact Galois correspondence; holds at `N = 0` and `a = 0`. | Verified |
| 7 | `L140` | `lag_of_size_ge_iff` | For all `N, j : ℕ` with `j ≤ R_3(N)`, `R_3(N) - G_3(N) ≥ j ↔ N ≤ M(R_3(N) - j)`. Both `ℕ`-subtractions are non-truncating (`G_3(N) ≤ R_3(N)` universally, and `hj : j ≤ R_3(N)` explicitly guards the RHS). | Verified |
| 8 | `L144` | `far_direct_sum` | If `FarShift A B t`, then `f(A ∪ (B + t)) = f(A) + f(B)`. Sound for all `A, B` (including empty sets). | Verified |
| 9 | `L149` | `defect_nonneg` | For all `N, M : ℕ`, `0 ≤ defect(N, M)` in `ℤ`, i.e., `R_3(N + M) ≤ R_3(N) + R_3(M)`. Non-trivial because `defect` is in `ℤ`. | Verified |
| 10 | `L153` | `lag_far_shift` | If `FarShift A B t`, then `lag(A ∪ (B + t)) = lag(A) + lag(B) - defect(|A|, |B|)` in `ℤ`. Handles `A = ∅` / `B = ∅` cleanly. | Verified |
| 11 | `L158` | `lag_far_shift_le` | If `FarShift A B t`, then `lag(A ∪ (B + t)) ≤ lag(A) + lag(B)` in `ℤ`. | Verified |
| 12 | `L163` | `coupled_union_lag` | For all finite `A, B ⊂ ℤ` and `t ∈ ℤ`, `lag(A ∪ (B + t)) = lag(A) + lag(B) - defect(|A|, |B|) + crossLoss(A, B, t) - overlapLoss(A, B, t)` in `ℤ`. Exact unconditional decomposition. (Non-blocking wording note on `overlapLoss` in docstring.) | Verified |
| 13 | `L169` | `cross_loss_nonneg` | For all `A, B, t`, `0 ≤ crossLoss(A, B, t)` in `ℤ`, i.e., `f(A ∪ (B + t)) ≤ f(A) + f(B)`. | Verified |
| 14 | `L173` | `overlap_loss_nonneg` | For all `A, B, t`, `0 ≤ overlapLoss(A, B, t)` in `ℤ`, i.e., `R_3(|A ∪ (B + t)|) ≤ R_3(|A| + |B|)`. | Verified |
| 15 | `L177` | `residue_union_direct_sum` | For `M > 0`, `T ⊆ [0, M)` admissible mod `M`, and any `A : ℤ → Finset ℤ`, `f(ResidueUnion M T A) = ∑_{r ∈ T} f(A r)`. | Verified |
| 16 | `L183` | `residue_union_iff_admissible` | For `M > 0` and `T ⊆ [0, M)`, `f(ResidueUnion M T A) = ∑_{r ∈ T} f(A r)` holds for all `A : ℤ → Finset ℤ` iff `Admissible M T`. Converse holds for both 3-distinct-residue APs and 2-residue `r' - r ≡ M/2` pairs. | Verified |
| 17 | `L189` | `not_admissible_zero_one` | `¬ Admissible 2 {0, 1}`. True (`0 + 0 ≡ 2·1 (mod 2)`). | Verified |
| 18 | `L193` | `admissible_pair_iff` | For all `M, r, r' ∈ ℤ`, `Admissible M {r, r'} ↔ r = r' ∨ ¬ (M ∣ 2(r' - r))`. Exhaustively verified on `M, r, r' ∈ [-6, 6]`. (Non-blocking docstring gloss note: docstring parenthetical assumes distinct canonical residues in `[0, M)`.) | Verified |
| 19 | `L198` | `lift_identity` | For `M > 0`, `T ⊆ [0, M)` admissible mod `M`, and finite `A ⊂ ℤ`, `f(lift M T A) = |T| · f(A)`. | Verified |
| 20 | `L203` | `lag_lift_pos_iff` | Under the same hypotheses, `0 < lag(lift M T A) ↔ |T| · f(A) < R_3(|T| · |A|)`. | Verified |
| 21 | `L208` | `lifts_eventually_not_deficient` | For any finite `A ⊂ ℤ` with `f(A) > 0`, there exists `n₁ : ℕ` such that for all `M > 0` and admissible `T ⊆ [0, M)`, if `|lift M T A| ≥ n₁` then `lag(lift M T A) ≤ 0`. Non-vacuous (admissible `T` of arbitrary size exist inside `[0, M/2)`). | Verified |
| 22 | `L215` | `two_sided_parity` | For all finite `A, B ⊂ ℤ`, `f(2A ∪ (2B + 1)) = max { |W_A| + |W_B| : W_A ⊆ A, W_B ⊆ B, ThreeAPFree W_A, ThreeAPFree W_B, ParityOk W_A W_B }`. Stress-tested including negative integers and empty sets. | Verified |
| 23 | `L223` | `two_sided_le` | For all finite `A, B ⊂ ℤ`, `f(2A ∪ (2B + 1)) ≤ f(A) + f(B)`. (Non-blocking stylistic note: docstring narrative "not a direct sum" is completed by theorem #24.) | Verified |
| 24 | `L229` | `two_sided_not_direct_sum` | For `A = B = {0, 1}`, `f(2A ∪ (2B + 1)) = 3` and `f({0, 1}) = 2` (so `3 < 4`). | Verified |
| 25 | `L236` | `reduced_form` | For all finite `V, C ⊂ ℤ` with every `c ∈ C` odd (`c % 2 = 1`), `f(2V ∪ C) = max { |S| + reduced(V, S) : S ⊆ C, ThreeAPFree S }`. Stress-tested including negative odd integers and empty sets. | Verified |
| 26 | `L243` | `single_centre_blocked_iff` | For finite `V ⊂ ℤ` and odd `c ∈ ℤ`, `f(2V ∪ {c}) = f(V) ↔ reduced(V, {c}) + 1 ≤ f(V)`. Avoids `ℕ`-subtraction trap at `V = ∅`. | Verified |
| 27 | `L249` | `pair_bound` | For finite `V, C ⊂ ℤ` with all `c ∈ C` odd and `f(2V ∪ C) = f(V)`: every `c ∈ C` satisfies `reduced(V, {c}) + 1 ≤ f(V)`, and every distinct pair `c ≠ c' ∈ C` satisfies `reduced(V, {c, c'}) + 2 ≤ f(V)`. Avoids `ℕ`-subtraction; non-vacuous with `|C| = 2`. | Verified |
| 28 | `L256` | `pair_bound_clique_cover` | Under the hypotheses of `pair_bound`, if `C ⊆ Vert`, `Parts` covers `Vert`, and every distinct pair `c ≠ c'` in any `P ∈ Parts` satisfies `f(V) ≤ reduced(V, {c, c'}) + 1`, then `|C| ≤ |Parts|`. Avoids `ℕ`-subtraction; non-vacuous and sharp. | Verified |
| 29 | `L266` | `G_three_five` | `G_3(5) = 3`. Matches `UPSTREAM_201.lean` (`L273`). Docstring host `{0, 3, 5, 6, 7}` independently verified to have `f = 3`. | Verified |
| 30 | `L270` | `R_three_five` | `R_3(5) = 4`. Matches `UPSTREAM_201.lean` (`L284`) and independent computation. | Verified |
| 31 | `L274` | `G_three_eleven` | `G_3(11) = 5` (exact value). | Verified |
| 32 | `L278` | `R_three_eleven` | `R_3(11) = 6`. Independently verified. | Verified |
| 33 | `L282` | `G_three_thirteen_le` | `G_3(13) ≤ 6` (upper bound; docstring accurately says "bound"). | Verified |
| 34 | `L286` | `R_three_thirteen` | `R_3(13) = 7`. Independently verified. | Verified |
| 35 | `L290` | `G_three_fourteen_le` | `G_3(14) ≤ 7`. Matches `UPSTREAM_201.lean` (`L332`). | Verified |
| 36 | `L294` | `R_three_fourteen` | `R_3(14) = 8`. Matches `UPSTREAM_201.lean` (`L313`) and independent computation. | Verified |
| 37 | `L298` | `G_three_sixteen_le` | `G_3(16) ≤ 7` (upper bound; docstring accurately says "bound"). | Verified |
| 38 | `L302` | `R_three_sixteen` | `R_3(16) = 8`. Independently verified. | Verified |
| 39 | `L306` | `deficient_sizes` | `Deficient 5 ∧ Deficient 11 ∧ Deficient 13 ∧ Deficient 14 ∧ Deficient 16`, i.e., `G_3(N) < R_3(N)` for `N ∈ {5, 11, 13, 14, 16}`. | Verified |
| 40 | `L310` | `doubling_law_refuted` | `¬ (∀ N : ℕ, R_3(2N) < 2 R_3(N) → G_3(2N) < R_3(2N))`. Non-vacuous refutation. | Verified |
| 41 | `L315` | `doubling_law_counterexample_two` | `R_3(4) < 2 R_3(2) ∧ G_3(4) = R_3(4)` (`3 < 4` and `G_3(4) = 3` since `M(2) = 3`). | Verified |
| 42 | `L320` | `doubling_law_counterexample_four` | `R_3(8) < 2 R_3(4) ∧ G_3(8) = R_3(8)` (`4 < 6` and `G_3(8) = 4` since `M(3) ≤ 6 < 8`). | Verified |

---

## 4. Aggressive Formalization Trap Audit

### 4.1 `ℕ`-Subtraction Truncation Audit
Every occurrence of `-` in code lines (`L58–326`) was inspected:
- **In `ℤ` (safe by type):** `lag` (`L86`), `FarShift` (`L90`), `defect` (`L91`), `crossLoss` (`L93`), `overlapLoss` (`L96`), `lag_far_shift` (`L154`), `coupled_union_lag` (`L165`), `admissible_pair_iff` (`L194`).
- **In `ℕ`:** Only `lag_of_size_ge_iff` (`L140`: `R 3 N - G 3 N ≥ j ↔ N ≤ M (R 3 N - j)`).
  - `R 3 N - G 3 N` never truncates because `G 3 N ≤ R 3 N` universally.
  - `R 3 N - j` never truncates because of the explicit hypothesis `(hj : j ≤ R 3 N)` (which specifically blocks the `N = 0, j = 1` truncation counterexample).
- **Avoided `ℕ`-subtractions:** `single_centre_blocked_iff` (`L244`), `pair_bound` (`L251–252`), and `pair_bound_clique_cover` (`L261`) all express `f(V) - 1` / `f(V) - 2` additively (`+ 1 ≤`, `+ 2 ≤`, `≤ ... + 1`), preventing truncation bugs at `V = ∅` (`f(V) = 0`) and `f(V) = 1`.

### 4.2 Division (`/`) and Modulo (`%`) Audit
- `Avoids` (`L105`): `(c + c') % 4 = 0 → ∀ w ∈ W, (c + c') / 4 ≠ w`. Exact over all of `ℤ` (including negative `c, c', w`) because `(c + c') % 4 = 0` implies exact divisibility `4 ∣ (c + c')`, where Euclidean and truncated quotients agree.
- `M_le` (`L132`): `a * (a + 1) / 2` in `ℕ` is exact because `a * (a + 1)` is always even.
- `hC : ∀ c ∈ C, c % 2 = 1` / `hc : c % 2 = 1` (`L236, L243, L249, L257`): In Lean 4 core (`Int.emod`), `c % 2 ∈ {0, 1}` for all `c : ℤ`, including negative odd integers (`(-1 : ℤ) % 2 = 1`). Thus `c % 2 = 1` is exact for all odd integers in `ℤ`.

### 4.3 Vacuity & Non-Vacuity Witnesses
- **Independent finite check of `R_3(0..16)`:**
  `{0:0, 1:1, 2:2, 3:2, 4:3, 5:4, 6:4, 7:4, 8:4, 9:5, 10:5, 11:6, 12:6, 13:7, 14:8, 15:8, 16:8}` — confirms `R_3(2), R_3(4), R_3(5), R_3(8), R_3(11), R_3(13), R_3(14), R_3(16)` in theorems #30, #32, #34, #36, #38, #41, #42.
- **Tight non-vacuity witness for `pair_bound` (`|C| = 2`) and `pair_bound_clique_cover`:**
  Take `V = {0, 1, 2, 3, 4}` (`f(V) = 4`), `C = {1, 3}`, `Vert = {1, 3, 5, 7}`, `Parts = {{1, 5}, {3, 7}}`:
  - Every element of `C` is odd, and `f(2V ∪ C) = f({0, 1, 2, 3, 4, 6, 8}) = 4 = f(V)`.
  - `reduced(V, {1}) = reduced(V, {3}) = 3` (`3 + 1 ≤ 4`), and `reduced(V, {1, 3}) = 2` (`2 + 2 ≤ 4`, exercising clause 2 of `Avoids` via `(1 + 3)/4 = 1`).
  - Both parts are certified: `reduced(V, {1, 5}) = 3` (via `W = {0, 3, 4}`) and `reduced(V, {3, 7}) = 3` (via `W = {0, 1, 4}`), so `f(V) = 4 ≤ 3 + 1`.
  - Conclusion `|C| ≤ |Parts|` gives `2 ≤ 2` (tight).
- **Empty-set & negative-integer stress tests:** `reduced_form`, `single_centre_blocked_iff`, `two_sided_parity`, and `admissible_pair_iff` were exhaustively tested on small sets including `∅` and negative integers (and `M ∈ [-6, 6]` for `admissible_pair_iff`) with 0 discrepancies.
- **No `sInf`/`sSup`/`Finset.sup` junk-value traps:** `G`, `M`, `maxAPFreeCard`, `reduced`, `two_sided_parity`, and `reduced_form` all operate on nonempty (and, for `M`, quadratically bounded) sets.
- **No interval off-by-one errors:** `R k N` uses `Finset.Icc (1 : ℤ) N` (`[1, N]`, card `N`), residue sets use `Finset.Ico (0 : ℤ) M` (`[0, M)`, card `M` for `M > 0`), and `Avoids` / `ParityOk` use strict inequalities `x < z`, `y < y'`, and `c ≠ c'`.

### 4.4 Minor Non-Blocking Docstring Observations (0 Blocking)
1. **`admissible_pair_iff` (`L192–194`):** The formal statement `Admissible M {r, r'} ↔ r = r' ∨ ¬ M ∣ 2 * (r' - r)` is exact for all `M, r, r' ∈ ℤ`. The docstring's parenthetical (*"for odd `M` every pair is, for even `M` the pairs with `r' - r ≡ M / 2` are not"*) implicitly assumes `r, r'` are distinct canonical residues in `[0, M)`. Non-blocking: the formal theorem is strictly stronger and true unconditionally.
2. **`two_sided_le` (`L222–225`):** The docstring says *"A two-sided parity set is not a direct sum: `f(2A ∪ (2B + 1)) ≤ f(A) + f(B)`"*, while strict inequality is established by the immediately following theorem `two_sided_not_direct_sum` (`L228–233`). Non-blocking stylistic pairing.
3. **`coupled_union_lag` (`L162–166`):** The docstring informally calls `overlapLoss` *"the increment sizes lost to the overlap"*; formally (`L95–96`) it is the `R_3`-drop `R_3(|A| + |B|) - R_3(|A ∪ (B + t)|)` induced by overlap. Non-blocking.

---

## 5. `comparator.json` Audit

Verified programmatically against `Challenge.lean`:
- `challenge_module`: `"Challenge"` (exact match)
- `solution_module`: `"Solution"` (exact match)
- `theorem_names`: **42 / 42** exact name and declaration-order match (`Erdos201.uniform` through `Erdos201.doubling_law_counterexample_four`), with no omitted, duplicated, renamed, or reordered theorems.
- `permitted_axioms`: `["propext", "Quot.sound", "Classical.choice"]` — standard Lean 4 axioms only (no `sorryAx`, no `Lean.ofReduceBool` / `Lean.trustCompiler`, no custom axioms).

---

## 6. Final Verdict

**Verdict: `MATCH / NON-VACUOUS`**

All 19 definitions (including 6 byte-identical upstream definitions from `google-deepmind/formal-conjectures` @ `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`) and all 42 compared theorem statements in `Challenge.lean` are mathematically faithful, non-vacuous, free of `ℕ`-subtraction, division/modulo, and interval off-by-one traps, and matched 42 / 42 in `comparator.json` under standard axioms only. No formal fixes are required.
