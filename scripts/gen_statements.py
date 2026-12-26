#!/usr/bin/env python3
"""Generate the statement blocks of Challenge.lean and Solution.lean from one list.

The compared theorems of version 0.4.0 are the two uniform bounds of version 0.2.0 (unchanged), the
structural theorems of version 0.3.0 (unchanged) and the characteristic-zero transfer theorems of
version 0.4.0.  Each statement is written once, in `HEADLINES`, with
the term of `Erdos201/Structural.lean` that proves it; this script writes the `sorry` statement into
Challenge.lean and the proof into Solution.lean, so the two statements are identical by
construction.  The definitions that the statements reach are copied word for word from the proof
modules into Challenge.lean (`DEFINITIONS`), in the same `open` context.

Usage: python3 scripts/gen_statements.py            (writes Challenge.lean and Solution.lean)
       python3 scripts/gen_statements.py --check    (exits 1 if the files would change)
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# (file, declaration name) copied word for word into Challenge.lean, in this order.
DEFINITIONS = [
    ("Erdos201/Level.lean", "M"),
    ("Erdos201/Level.lean", "lag"),
    ("Erdos201/Level.lean", "Deficient"),
    ("Erdos201/Unions.lean", "FarShift"),
    ("Erdos201/Unions.lean", "defect"),
    ("Erdos201/Unions.lean", "crossLoss"),
    ("Erdos201/Unions.lean", "overlapLoss"),
    ("Erdos201/Residues.lean", "Admissible"),
    ("Erdos201/Residues.lean", "ResidueUnion"),
    ("Erdos201/Residues.lean", "lift"),
    ("Erdos201/Dilated.lean", "Avoids"),
    ("Erdos201/Dilated.lean", "reduced"),
    ("Erdos201/Dilated.lean", "ParityOk"),
    ("Erdos201/Proxy.lean", "IsAPParam"),
    ("Erdos201/Proxy.lean", "Gr"),
]

# definitions that need a variable line of their own in Challenge.lean (inside the namespace)
VARIABLE_LINES = {}

# name, statement (without `theorem NAME :` and without the proof), proof term, doc comment
HEADLINES = [
    ("uniform", "(N : ℕ) : 1242209 * R 3 N ≤ 5120000 * G 3 N", "uniform_thm N",
     "For every `N`, `1242209 * R 3 N ≤ 5120000 * G 3 N`, that is `G 3 N ≥ 0.2426… * R 3 N` (version 0.2.0, unchanged)."),
    ("elementary", "(N : ℕ) : 31 * R 3 N ≤ 128 * G 3 N", "elementary_thm N",
     "For every `N`, `31 * R 3 N ≤ 128 * G 3 N`, that is `G 3 N ≥ 31/128 * R 3 N` (version 0.2.0, unchanged)."),
    ("affine_invariance", "(A : Finset ℤ) (k b : ℤ) (hk : k ≠ 0) :\n    (A.image fun x => k * x + b).maxAPFreeCard 3 = A.maxAPFreeCard 3",
     "maxAPFreeCard_image_affine A k b hk",
     "**Affine invariance of the level** (first published here). `f(k • A + b) = f(A)` for `k ≠ 0`."),
    ("quadratic_bound", "(A : Finset ℤ) :\n    2 * A.card ≤ A.maxAPFreeCard 3 * (A.maxAPFreeCard 3 + 1)",
     "two_mul_card_le A",
     "**The quadratic bound.** A host of `N` points of level `a` has `2 * N ≤ a * (a + 1)` (the inequality inside the proof of deficient-hosts notes, Lemma 3 (4))."),
    ("M_le", "(a : ℕ) : M a ≤ a * (a + 1) / 2", "M_le_thm a",
     "**The quadratic bound in terms of `M`.** `M a ≤ a (a + 1) / 2` (deficient-hosts notes, Lemma 3 (4))."),
    ("G_le_iff_M", "(N a : ℕ) : G 3 N ≤ a ↔ N ≤ M a", "G_three_le_iff_thm N a",
     "**The criterion through `M`.** `G 3 N ≤ a` exactly when `M a ≥ N` (deficient-hosts notes, Lemma 3 (1))."),
    ("lag_of_size_ge_iff", "(N j : ℕ) (hj : j ≤ R 3 N) : R 3 N - G 3 N ≥ j ↔ N ≤ M (R 3 N - j)",
     "lag_of_size_ge_iff_thm N j hj",
     "**The lag criterion through `M`.** For `j ≤ R 3 N`, the lag `R 3 N - G 3 N` of the size `N` is at least `j` exactly when `M (R 3 N - j) ≥ N` (deficient-hosts notes, Lemma 3 (2))."),
    ("far_direct_sum", "(A B : Finset ℤ) (t : ℤ) (h : FarShift A B t) :\n    (A ∪ B.image (fun b => b + t)).maxAPFreeCard 3 = A.maxAPFreeCard 3 + B.maxAPFreeCard 3",
     "maxAPFreeCard_farShift h",
     "**Far direct sums are additive.** `f(A ∪ (B + t)) = f(A) + f(B)` for a far shift `t` (deficient-hosts notes, Lemma 12)."),
    ("defect_nonneg", "(N M : ℕ) : 0 ≤ defect N M", "defect_nonneg_thm N M",
     "**The defect is nonnegative.** `D(N, M) = R 3 N + R 3 M - R 3 (N + M) ≥ 0` (the subadditivity defect of the deficient-hosts notes)."),
    ("lag_far_shift", "(A B : Finset ℤ) (t : ℤ) (h : FarShift A B t) :\n    lag (A ∪ B.image (fun b => b + t)) = lag A + lag B - defect A.card B.card",
     "lag_farShift h",
     "**The lag of a far direct sum** is `lag A + lag B - D(|A|, |B|)` (deficient-hosts notes, Lemma 12)."),
    ("lag_far_shift_le", "(A B : Finset ℤ) (t : ℤ) (h : FarShift A B t) :\n    lag (A ∪ B.image (fun b => b + t)) ≤ lag A + lag B",
     "(lag_farShift_le h).1",
     "**The lag of a far direct sum is at most the sum of the lags** (a consequence of deficient-hosts notes, Lemma 12)."),
    ("coupled_union_lag", "(A B : Finset ℤ) (t : ℤ) :\n    lag (A ∪ B.image (fun b => b + t)) =\n      lag A + lag B - defect A.card B.card + crossLoss A B t - overlapLoss A B t",
     "lag_union A B t",
     "**The lag of a coupled union** `A ∪ (B + t)` is `lag A + lag B - D(|A|, |B|) + c - i`, where `c` is the cross-loss `f(A) + f(B) - f(A ∪ (B + t))` and `i` the overlap loss `R 3 (|A| + |B|) - R 3 (|A ∪ (B + t)|)`, the drop of `R 3` caused by the overlap of the two parts (deficient-hosts notes, Lemma 14 (2))."),
    ("cross_loss_nonneg", "(A B : Finset ℤ) (t : ℤ) : 0 ≤ crossLoss A B t", "crossLoss_nonneg A B t",
     "The cross-loss `c` of the coupled-union lag identity is at least `0`."),
    ("overlap_loss_nonneg", "(A B : Finset ℤ) (t : ℤ) : 0 ≤ overlapLoss A B t", "overlapLoss_nonneg A B t",
     "The overlap loss `i` of the coupled-union lag identity, `R 3 (|A| + |B|) - R 3 (|A ∪ (B + t)|)`, is at least `0`."),
    ("residue_union_direct_sum", "(M : ℤ) (T : Finset ℤ) (A : ℤ → Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M)\n    (hA : Admissible M T) :\n    (ResidueUnion M T A).maxAPFreeCard 3 = ∑ r ∈ T, (A r).maxAPFreeCard 3",
     "maxAPFreeCard_ResidueUnion hM hT hA",
     "**Residue unions with admissible residues are direct sums.** `f(⋃_r (M • A r + r)) = ∑_r f(A r)` (deficient-hosts notes, Lemma 10 (1))."),
    ("residue_union_iff_admissible", "(M : ℤ) (T : Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M) :\n    (∀ A : ℤ → Finset ℤ, (ResidueUnion M T A).maxAPFreeCard 3 = ∑ r ∈ T, (A r).maxAPFreeCard 3) ↔\n      Admissible M T",
     "maxAPFreeCard_ResidueUnion_iff hM hT",
     "**The characterization by admissibility** (first published here). The identity holds for every choice of blocks exactly when the residue set is admissible (free of non-trivial progressions modulo `M`)."),
    ("not_admissible_zero_one", ": ¬ Admissible 2 {0, 1}", "not_admissible_zero_one_thm",
     "`{0, 1}` is not an admissible pair of residues modulo `2` (first published here)."),
    ("admissible_pair_iff", "(M r r' : ℤ) :\n    Admissible M {r, r'} ↔ r = r' ∨ ¬ M ∣ 2 * (r' - r)", "admissible_pair_iff_thm r r'",
     "**The pair criterion** (first published here). A pair of residues is admissible exactly when `M` does not divide `2 (r' - r)`: a singleton (`r = r'`) is always admissible; for distinct residues `r, r'` in `{0, …, M - 1}` with `M > 0`, every pair is admissible when `M` is odd, and when `M` is even exactly the pairs with `|r' - r| = M / 2` are not."),
    ("lift_identity", "(M : ℤ) (T A : Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) :\n    (lift M T A).maxAPFreeCard 3 = T.card * A.maxAPFreeCard 3",
     "maxAPFreeCard_lift hM hT hA A",
     "**The lift identity.** `f(lift M T A) = |T| * f(A)` for admissible `T` (deficient-hosts notes, Lemma 10 (2))."),
    ("lag_lift_pos_iff", "(M : ℤ) (T A : Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) :\n    0 < lag (lift M T A) ↔ T.card * A.maxAPFreeCard 3 < R 3 (T.card * A.card)",
     "lag_lift_pos_iff_thm hM hT hA A",
     "**The lag criterion for a lift.** A lift has positive lag exactly when the interval beats it: `|T| * f(A) < R 3 (|T| * |A|)` (the deficiency of a lift in deficient-hosts notes, Lemma 10 (2), with the lift identity)."),
    ("lifts_eventually_not_deficient", "(A : Finset ℤ) (hA : 0 < A.maxAPFreeCard 3) :\n    ∃ n₁ : ℕ, ∀ (M : ℤ) (T : Finset ℤ), 0 < M → T ⊆ Ico 0 M → Admissible M T →\n      n₁ ≤ (lift M T A).card → ¬ 0 < lag (lift M T A)",
     "lifts_eventually_not_deficient_thm A hA",
     "**Lifts of a fixed host of positive level have positive lag at finitely many sizes only**, by Roth's theorem (deficient-hosts notes, Lemma 10 (2))."),
    ("two_sided_parity", "(A B : Finset ℤ) :\n    ((A.image (fun x => 2 * x)) ∪ (B.image (fun y => 2 * y + 1))).maxAPFreeCard 3 =\n      (Finset.sup ((A.powerset ×ˢ B.powerset).filter (fun p : Finset ℤ × Finset ℤ =>\n        ThreeAPFree ((p.1 : Finset ℤ) : Set ℤ) ∧ ThreeAPFree ((p.2 : Finset ℤ) : Set ℤ) ∧\n          ParityOk p.1 p.2)) (fun p => (p.1 : Finset ℤ).card + p.2.card))",
     "maxAPFreeCard_twoSided A B",
     "**The value on a two-sided parity set.** `f(2A ∪ (2B + 1))` is the largest `|W_A| + |W_B|` over free sets under the two cross-constraints (deficient-hosts notes, Lemma 14 (1))."),
    ("two_sided_le", "(A B : Finset ℤ) :\n    ((A.image (fun x => 2 * x)) ∪ (B.image (fun y => 2 * y + 1))).maxAPFreeCard 3 ≤\n      A.maxAPFreeCard 3 + B.maxAPFreeCard 3",
     "maxAPFreeCard_twoSided_le A B",
     "**A two-sided parity set is subadditive.** `f(2A ∪ (2B + 1)) ≤ f(A) + f(B)`; the inequality can be strict (`two_sided_not_direct_sum`) (deficient-hosts notes, Lemma 14 (1))."),
    ("two_sided_not_direct_sum", ":\n    (((({0, 1} : Finset ℤ)).image (fun x => 2 * x)) ∪\n      (({0, 1} : Finset ℤ)).image (fun y => 2 * y + 1)).maxAPFreeCard 3 = 3 ∧\n    (({0, 1} : Finset ℤ)).maxAPFreeCard 3 = 2",
     "twoSided_not_direct_sum",
     "**The inequality can be strict** (kernel-decided): for `A = B = {0, 1}`, `f({0, 1, 2, 3}) = 3 < 4 = f(A) + f(B)` (the example of deficient-hosts notes, Lemma 14 (1))."),
    ("reduced_form", "(V : Finset ℤ) (C : Finset ℤ) (hC : ∀ c ∈ C, c % 2 = 1) :\n    ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 =\n      (C.powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ))).sup\n        (fun S => S.card + reduced V S)",
     "maxAPFreeCard_reduced V hC",
     "**The reduced form of a dilated host.** `f(2V ∪ C)` is the largest `|S| + h(S)` over the progression-free subsets `S` of the odd set `C`, where `h(S)` is the largest size of a free subset of `V` that avoids `S` (deficient-hosts notes, Lemma 5)."),
    ("single_centre_blocked_iff", "(V : Finset ℤ) (c : ℤ) (hc : c % 2 = 1) :\n    ((V.image (fun v => 2 * v)) ∪ {c}).maxAPFreeCard 3 = V.maxAPFreeCard 3 ↔\n      (reduced V {c} : ℕ) + 1 ≤ V.maxAPFreeCard 3",
     "single_centre_blocked_iff_thm V hc",
     "**One centre.** An odd `c` is blocked for `2V` exactly when no maximum free set of `V` avoids it (the sum-blocking criterion of the deficient-hosts notes, after Lemma 6)."),
    ("pair_bound", "(V : Finset ℤ) (C : Finset ℤ) (hC : ∀ c ∈ C, c % 2 = 1)\n    (h : ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 = V.maxAPFreeCard 3) :\n    (∀ c ∈ C, (reduced V {c} : ℕ) + 1 ≤ V.maxAPFreeCard 3) ∧\n      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → (reduced V {c, c'} : ℕ) + 2 ≤ V.maxAPFreeCard 3)",
     "pair_bound_thm V hC h",
     "**The pair bound** (first published here). If `f(2V ∪ C) = f(V)`, every centre of `C` is blocked for `2V` and no two distinct centres of `C` leave a free subset of `V` with `f(V) - 1` elements avoiding both."),
    ("pair_bound_clique_cover", "(V : Finset ℤ) (C Vert : Finset ℤ) (Parts : Finset (Finset ℤ))\n    (hC : ∀ c ∈ C, c % 2 = 1)\n    (h : ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 = V.maxAPFreeCard 3)\n    (hCV : C ⊆ Vert) (hcover : ∀ c ∈ Vert, ∃ P ∈ Parts, c ∈ P)\n    (hcert : ∀ P ∈ Parts, ∀ c ∈ P, ∀ c' ∈ P, c ≠ c' →\n      V.maxAPFreeCard 3 ≤ (reduced V {c, c'} : ℕ) + 1) :\n    C.card ≤ Parts.card",
     "pair_bound_clique_cover_thm V hC h hCV hcover hcert",
     "**The clique-cover form of the pair bound** (first published here). Under the hypothesis of the pair bound, if the centres are covered by parts in which every pair is certified (a free subset of `V` with `f(V) - 1` elements avoids the pair), then `|C|` is at most the number of parts."),
    ("G_three_five", ": G 3 5 = 3", "G_three_five_thm",
     "**Kernel-decided value.** `G 3 5 = 3` (the public 5-point host `0, 3, 5, 6, 7`)."),
    ("R_three_five", ": R 3 5 = 4", "R_three_five_thm", "**Kernel-decided value.** `R 3 5 = 4`."),
    ("G_three_eleven", ": G 3 11 = 5", "G_three_eleven_thm",
     "**Kernel-decided value.** `G 3 11 = 5` (the public 11-point host of level `5`)."),
    ("R_three_eleven", ": R 3 11 = 6", "R_three_eleven_thm", "**Kernel-decided value.** `R 3 11 = 6`."),
    ("G_three_thirteen_le", ": G 3 13 ≤ 6", "G_three_thirteen_le_thm",
     "**Kernel-decided bound.** `G 3 13 ≤ 6` (the public 13-point host of level `6`)."),
    ("R_three_thirteen", ": R 3 13 = 7", "R_three_thirteen_thm", "**Kernel-decided value.** `R 3 13 = 7`."),
    ("G_three_fourteen_le", ": G 3 14 ≤ 7", "G_three_fourteen_le_thm",
     "**Kernel-decided bound.** `G 3 14 ≤ 7` (a 14-point subset of the 16-point host, of level at most `7`)."),
    ("R_three_fourteen", ": R 3 14 = 8", "R_three_fourteen_thm", "**Kernel-decided value.** `R 3 14 = 8`."),
    ("G_three_sixteen_le", ": G 3 16 ≤ 7", "G_three_sixteen_le_thm",
     "**Kernel-decided bound.** `G 3 16 ≤ 7` (the public 16-point host of level `7`)."),
    ("R_three_sixteen", ": R 3 16 = 8", "R_three_sixteen_thm", "**Kernel-decided value.** `R 3 16 = 8`."),
    ("deficient_sizes", ": Deficient 5 ∧ Deficient 11 ∧ Deficient 13 ∧ Deficient 14 ∧ Deficient 16",
     "deficient_sizes_thm",
     "**Five deficient sizes, kernel-decided.** `5`, `11`, `13`, `14` and `16` are deficient: `G 3 N < R 3 N`."),
    ("doubling_law_refuted", ":\n    ¬ (∀ N : ℕ, R 3 (2 * N) < 2 * R 3 N → G 3 (2 * N) < R 3 (2 * N))",
     "doubling_law_refuted_thm",
     "**The naive doubling law is false** (deficient-hosts notes, Proposition 15): at `N = 2`, `R 3 4 = 3 < 4 = 2 * R 3 2` but `G 3 4 = R 3 4 = 3`."),
    ("doubling_law_counterexample_two", ":\n    R 3 (2 * 2) < 2 * R 3 2 ∧ G 3 (2 * 2) = R 3 (2 * 2)",
     "doubling_law_counterexample_two_thm", "The counterexample `N = 2` to the naive doubling law, spelled out."),
    ("doubling_law_counterexample_four", ":\n    R 3 (2 * 4) < 2 * R 3 4 ∧ G 3 (2 * 4) = R 3 (2 * 4)",
     "doubling_law_counterexample_four_thm",
     "The second counterexample to the naive doubling law, `N = 4`: `R 3 8 = 4 < 6 = 2 * R 3 4` and `G 3 8 = 4`."),
    ("isAPOfLength_iff_isAPParam",
     ".{u} {α : Type u} [AddCommMonoid α] [DecidableEq α] (U : Finset α) (k : ℕ) :\n    ((U : Set α)).IsAPOfLength k ↔ IsAPParam U k",
     "isAPOfLength_iff_isAPParam_thm U k",
     "**The upstream reading and the parametrized reading of a finite progression agree**: a finite set is a `k`-term progression in the sense of `google-deepmind/formal-conjectures` exactly when it carries an injective list of `k` of its points with constant step. (The bridging lemma of the transfer theorems of version 0.4.0; `int_proxy` records their provenance.)"),
    ("maxAPFreeCard_image_of_injective_addMonoidHom",
     ".{u, v} {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] (f : V →+ W)\n    (hf : Function.Injective f) (s : Finset V) (k : ℕ) :\n    (s.map (⟨f, hf⟩ : V ↪ W)).maxAPFreeCard k = s.maxAPFreeCard k",
     "maxAPFreeCard_image_of_injective_addMonoidHom_thm f hf s k",
     "**An injective homomorphism of abelian groups never changes a level**: for every `k`, the image of `s` under `f` has the same `maxAPFreeCard k` as `s`. (The invariance of the level under an embedding is elementary; its Lean proof belongs to the transfer theorems of version 0.4.0, see `int_proxy`.)"),
    ("int_proxy",
     ".{u} {V : Type u} [AddCommGroup V] [Module ℚ V] (s : Finset V) :\n    ∃ t : Finset ℤ, t.card = s.card ∧ ∀ k : ℕ, t.maxAPFreeCard k = s.maxAPFreeCard k",
     "int_proxy_thm s",
     "**Integer proxies in characteristic zero.** Every finite set `s` of a vector space over `ℚ` (so of `ℚ`, `ℝ`, `ℂ`, `ℚ^n`, …) has an *integer proxy*: a set `t` of integers with `t.card = s.card` and `t.maxAPFreeCard k = s.maxAPFreeCard k` for every `k` at once. The reduction is classical and is not claimed as new: finite sets of reals are sent to sets of integers without changing their pattern of progressions by taking coordinates in a basis over `ℚ`, clearing denominators and packing the coordinates into one integer (a Freiman-type embedding, in the spirit of Riddell (1969), who states the function for sets of real numbers). What this repository adds is the Lean 4 proof on the upstream definitions; no earlier Lean 4 formalization of it was found on 25 December 2026 in the sources checked (see the README)."),
    ("G_le_maxAPFreeCard",
     ".{u} {V : Type u} [AddCommGroup V] [Module ℚ V] (k N : ℕ) (s : Finset V) (hs : s.card = N) :\n    G k N ≤ s.maxAPFreeCard k",
     "G_le_maxAPFreeCard_thm k N s hs",
     "**The integer guarantee is the guarantee of every vector space over `ℚ`**. For every finite set `s` of `N` points of reals (or of any vector space over `ℚ`), `G k N ≤ s.maxAPFreeCard k`: every such set contains `G k N` points without a `k`-term progression. (The consequence of the classical integer-proxy reduction `int_proxy` for the function of Riddell (1969); not claimed as new.)"),
    ("uniform_real",
     "(N : ℕ) (s : Finset ℝ) (hs : s.card = N) :\n    1242209 * R 3 N ≤ 5120000 * s.maxAPFreeCard 3",
     "uniform_real_thm N s hs",
     "**The uniform bound of version 0.2.0 holds for sets of reals**: every set of `N` reals contains at least `(1242209 / 5120000) * R 3 N` points without a 3-term progression (the bound of version 0.2.0, transferred along the integer proxy `int_proxy`)."),
    ("Gr_eq_G", "(k N : ℕ) : Gr k N = G k N", "Gr_eq_G_thm k N",
     "**Riddell's real-valued function is `Erdos201.G`**. `Gr k N`, the sharp guarantee for sets of `N` reals (the reading of Riddell (1969)), equals `G k N` for all `k` and `N`: the integer statement of `google-deepmind/formal-conjectures` is the real-valued statement of the literature. The equality of the two readings is classical and is not claimed as new here; the Lean 4 proof is this repository's (no earlier Lean 4 formalization was found on 25 December 2026 in the sources checked, see the README)."),
]


OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "«": "»"}
CLOSE = {v: k for k, v in OPEN.items()}


def balanced(fragment):
    """Net bracket depth of a fragment of Lean source, ignoring comments and strings."""
    depth = 0
    k = 0
    while k < len(fragment):
        two = fragment[k:k + 2]
        if two == "/-":
            e = fragment.find("-/", k + 2)
            k = len(fragment) if e < 0 else e + 2
            continue
        if two == "--":
            e = fragment.find("\n", k)
            k = len(fragment) if e < 0 else e
            continue
        ch = fragment[k]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        k += 1
    return depth


def declaration(path, name):
    """The text of a top-level declaration `def name` / `noncomputable def name`: its docstring,
    its header and the lines of its body up to the first line after which the brackets balance."""
    lines = (ROOT / path).read_text(encoding="utf-8").split("\n")
    pat = re.compile(r"^(noncomputable )?def " + re.escape(name) + r"\b")
    idx = [i for i, line in enumerate(lines) if pat.match(line)]
    if len(idx) != 1:
        sys.exit(f"definition {name} found {len(idx)} times in {path}")
    i = idx[0]
    start = i
    if i > 0 and lines[i - 1].strip() == "-/":
        k = i - 1
        while not lines[k].startswith("/--"):
            k -= 1
        start = k
    body = []
    j = i
    while True:
        body.append(lines[j])
        j += 1
        if ":=" in "\n".join(body) and balanced("\n".join(body)) == 0 and (
                j >= len(lines) or lines[j].strip() == ""):
            break
    if j < len(lines) and lines[j].strip() != "":
        sys.exit(f"definition {name} in {path} does not end where expected (next line: {lines[j]!r})")
    return "\n".join(body).rstrip() + "\n"


HEADER_CHALLENGE = '''/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
/-!
# Challenge: Erdős Problem #201 — uniform `k = 3` lower bounds, the structure of hosts, and hosts in characteristic zero

[Erdős Problem #201](https://www.erdosproblems.com/201) compares two functions for sets without a
`k`-term arithmetic progression: `R k N`, the largest size of such a subset of `{1, …, N}`, and
`G k N`, the largest `m` such that every set of `N` integers contains such a subset of size `m`.
Both of its questions are open and are **not** claimed here: `erdos_201.parts.i`, the size of
`G k N`, and `erdos_201.parts.ii`, whether `R 3 N / G 3 N` tends to `1`.

This file states the theorems of version 0.4.0; each is left as a `sorry` here and proved in
`Solution.lean`. The six definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`,
`Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R` and `Erdos201.G` are copied word for
word from `Erdos201/Pinned.lean`, which copies them from
`FormalConjectures/ErdosProblems/201.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` of google-deepmind/formal-conjectures
(commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), so that this file depends on Mathlib only.
The further definitions (`M`, `lag`, `Deficient`, `FarShift`, `defect`, `crossLoss`, `overlapLoss`,
`Admissible`, `ResidueUnion`, `lift`, `Avoids`, `reduced`, `ParityOk`, `IsAPParam`, `Gr`) are copied
word for word from the proof modules `Erdos201/Level.lean` to `Erdos201/Proxy.lean`, in the same
scope (`scripts/verify_statements.py` checks both copies by text).

A *host* is a finite set of integers and its *level* is `A.maxAPFreeCard 3`, the largest size of a
subset without a 3-term arithmetic progression. Every statement below is either one of the two
uniform lower bounds of version 0.2.0 (`uniform`, `elementary`), a statement about all hosts
(affine invariance, the quadratic bound, the exact criteria through `M`, direct sums, coupled
unions, residue unions and lifts, two-sided parity sets, the reduced form and the pair bound of
dilated hosts), or a kernel-decided finite value (`G 3 5`, `R 3 5`, …, the five deficient sizes
and the two counterexamples to the doubling law), or a theorem of version 0.4.0 about hosts in
characteristic zero (every finite set of reals, or of any vector space over `ℚ`, has an integer
proxy with the same level for every `k`; the integer guarantee `G k N` is the guarantee of every
such space; Riddell's real-valued function `Gr` equals `G`; the uniform bound holds over the reals;
an injective homomorphism of abelian groups never changes a level). Nothing here decides whether
`R 3 N / G 3 N` tends to `1`, whether infinitely many sizes are deficient, or whether a host of lag
three exists.

Where a docstring cites the *deficient-hosts notes*, it names a statement of `docs/THEOREMS.md`
in `rolottr/erdos-201-deficient-hosts` (version 0.1.0, 23 December 2026) that the theorem
formalizes. The affine invariance of the level, the characterization of residue unions by
admissibility, the pair criterion with its example `{0, 1}` modulo `2`, and the pair bound with
its clique-cover form are first published here. The six theorems of version 0.4.0 on hosts in
characteristic zero formalize in Lean 4 a classical reduction (coordinates in a basis over `ℚ`,
denominators cleared, one integer per point), which is not claimed as new; no earlier Lean 4
formalization of it was found on 25 December 2026 in the sources checked (the README lists them).
The kernel-decided hosts are the public sets of
`backlands420/erdos-201-separations`; their levels are re-decided in the kernel, not imported.
-/

@[expose] public section

-- Definition extracts from google-deepmind/formal-conjectures at ecc6eb8fff91580c0a16ad135adae1d1323b2c35.
variable {α : Type*} [AddCommMonoid α]
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1
noncomputable def Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ :=
  open scoped Classical in
  (s.powerset.filter fun t : Finset α ↦ (t : Set α).IsAPOfLengthFree k).sup Finset.card

namespace Erdos201
open Finset
/-- $R_k(N)$ is the largest size of a progression-free subset of $\\{1,\\ldots,N\\}$. -/
noncomputable def R (k N : ℕ) : ℕ :=
  (Finset.Icc (1 : ℤ) N).maxAPFreeCard k

/-- $G_k(N)$ is the sharp progression-free subset-size guarantee for arbitrary
sets of $N$ integers. -/
noncomputable def G (k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m}

-- Definition extracts from the proof modules Erdos201/Level.lean to Erdos201/Proxy.lean.
'''

HEADER_SOLUTION = '''module

public import Erdos201.Structural

/-!
# Solution: Erdős Problem #201 — uniform `k = 3` lower bounds, the structure of hosts, and hosts in characteristic zero

Proves the theorems stated in `Challenge.lean`. Each proof is the corresponding theorem of the
project: `uniform_thm` and `elementary_thm` from `Erdos201/Uniform.lean` for the two uniform bounds
of version 0.2.0, the structural theorems of the modules `Erdos201/Search.lean` to
`Erdos201/Dilated.lean` for those of version 0.3.0, and the theorems of `Erdos201/Proxy.lean` for
those of version 0.4.0. The statements are the same as in `Challenge.lean`, and the
definitions they mention are those of the proof modules, whose text `Challenge.lean` copies. There
is no `sorry`, `admit` or `native_decide` in this file or in anything it imports, and the theorems
depend only on `propext`, `Classical.choice` and `Quot.sound` (`scripts/lean_gate.py` checks this
out of band). A docstring that cites the *deficient-hosts notes* names the statement of
`docs/THEOREMS.md` in `rolottr/erdos-201-deficient-hosts` (version 0.1.0) that the theorem
formalizes; a docstring marked *first published here* does not. The theorems of version 0.4.0 on
hosts in characteristic zero formalize a classical reduction, which is not claimed as new; their
docstrings say so.

The finite values (`G 3 5 = 3`, `R 3 14 = 8`, …) are decided by the kernel alone. A lower bound for
`R 3 N`, or for the level of a host, is an explicit progression-free subset; a lower bound for
`G 3 N` follows from the quadratic bound (`G_three_gt_of_two_mul_lt`). An upper bound is a `false`
answer of the complete search of `Erdos201/Search.lean` (`Search.go`), evaluated by `decide`, on
the interval or on the host; `G 3 14 ≤ 7` follows from it by the inclusion of the 14-point host in
the 16-point one.
-/

@[expose] public section

namespace Erdos201
open Finset
'''


def main():
    check = "--check" in sys.argv
    defs = "".join(VARIABLE_LINES.get(path, "") + declaration(path, name) for path, name in DEFINITIONS)
    challenge = [HEADER_CHALLENGE, defs, "\n"]
    solution = [HEADER_SOLUTION]
    for name, stmt, proof, doc in HEADLINES:
        # the statement of `two_sided_parity` filters by a classical predicate: same scope on both sides
        prefix = "open scoped Classical in\n" if name == "two_sided_parity" else ""
        # a statement that begins with `.{u}` names its universes explicitly (they must be the same
        # in both files for the registry's comparator, which compares the exported declarations)
        gap = "" if stmt.startswith(".") else " "
        challenge.append(f"{prefix}/-- {doc} -/\ntheorem {name}{gap}{stmt} := by\n  sorry\n\n")
        solution.append(f"{prefix}/-- {doc} -/\ntheorem {name}{gap}{stmt} :=\n  {proof}\n\n")
    challenge.append("end Erdos201\n\nend\n")
    solution.append("end Erdos201\n\nend\n")
    new = {"Challenge.lean": "".join(challenge), "Solution.lean": "".join(solution)}
    changed = []
    for fname, text in new.items():
        path = ROOT / fname
        old = path.read_text(encoding="utf-8") if path.exists() else None
        if old != text:
            changed.append(fname)
            if not check:
                path.write_text(text, encoding="utf-8")
    if check:
        if changed:
            sys.exit("would change: " + ", ".join(changed))
        print(f"unchanged: {len(HEADLINES)} statements, {len(DEFINITIONS)} definitions")
    else:
        print("wrote " + ", ".join(new) + f" ({len(HEADLINES)} statements, {len(DEFINITIONS)} definitions)")


if __name__ == "__main__":
    main()
