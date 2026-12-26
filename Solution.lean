module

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
/-- For every `N`, `1242209 * R 3 N ≤ 5120000 * G 3 N`, that is `G 3 N ≥ 0.2426… * R 3 N` (version 0.2.0, unchanged). -/
theorem uniform (N : ℕ) : 1242209 * R 3 N ≤ 5120000 * G 3 N :=
  uniform_thm N

/-- For every `N`, `31 * R 3 N ≤ 128 * G 3 N`, that is `G 3 N ≥ 31/128 * R 3 N` (version 0.2.0, unchanged). -/
theorem elementary (N : ℕ) : 31 * R 3 N ≤ 128 * G 3 N :=
  elementary_thm N

/-- **Affine invariance of the level** (first published here). `f(k • A + b) = f(A)` for `k ≠ 0`. -/
theorem affine_invariance (A : Finset ℤ) (k b : ℤ) (hk : k ≠ 0) :
    (A.image fun x => k * x + b).maxAPFreeCard 3 = A.maxAPFreeCard 3 :=
  maxAPFreeCard_image_affine A k b hk

/-- **The quadratic bound.** A host of `N` points of level `a` has `2 * N ≤ a * (a + 1)` (the inequality inside the proof of deficient-hosts notes, Lemma 3 (4)). -/
theorem quadratic_bound (A : Finset ℤ) :
    2 * A.card ≤ A.maxAPFreeCard 3 * (A.maxAPFreeCard 3 + 1) :=
  two_mul_card_le A

/-- **The quadratic bound in terms of `M`.** `M a ≤ a (a + 1) / 2` (deficient-hosts notes, Lemma 3 (4)). -/
theorem M_le (a : ℕ) : M a ≤ a * (a + 1) / 2 :=
  M_le_thm a

/-- **The criterion through `M`.** `G 3 N ≤ a` exactly when `M a ≥ N` (deficient-hosts notes, Lemma 3 (1)). -/
theorem G_le_iff_M (N a : ℕ) : G 3 N ≤ a ↔ N ≤ M a :=
  G_three_le_iff_thm N a

/-- **The lag criterion through `M`.** For `j ≤ R 3 N`, the lag `R 3 N - G 3 N` of the size `N` is at least `j` exactly when `M (R 3 N - j) ≥ N` (deficient-hosts notes, Lemma 3 (2)). -/
theorem lag_of_size_ge_iff (N j : ℕ) (hj : j ≤ R 3 N) : R 3 N - G 3 N ≥ j ↔ N ≤ M (R 3 N - j) :=
  lag_of_size_ge_iff_thm N j hj

/-- **Far direct sums are additive.** `f(A ∪ (B + t)) = f(A) + f(B)` for a far shift `t` (deficient-hosts notes, Lemma 12). -/
theorem far_direct_sum (A B : Finset ℤ) (t : ℤ) (h : FarShift A B t) :
    (A ∪ B.image (fun b => b + t)).maxAPFreeCard 3 = A.maxAPFreeCard 3 + B.maxAPFreeCard 3 :=
  maxAPFreeCard_farShift h

/-- **The defect is nonnegative.** `D(N, M) = R 3 N + R 3 M - R 3 (N + M) ≥ 0` (the subadditivity defect of the deficient-hosts notes). -/
theorem defect_nonneg (N M : ℕ) : 0 ≤ defect N M :=
  defect_nonneg_thm N M

/-- **The lag of a far direct sum** is `lag A + lag B - D(|A|, |B|)` (deficient-hosts notes, Lemma 12). -/
theorem lag_far_shift (A B : Finset ℤ) (t : ℤ) (h : FarShift A B t) :
    lag (A ∪ B.image (fun b => b + t)) = lag A + lag B - defect A.card B.card :=
  lag_farShift h

/-- **The lag of a far direct sum is at most the sum of the lags** (a consequence of deficient-hosts notes, Lemma 12). -/
theorem lag_far_shift_le (A B : Finset ℤ) (t : ℤ) (h : FarShift A B t) :
    lag (A ∪ B.image (fun b => b + t)) ≤ lag A + lag B :=
  (lag_farShift_le h).1

/-- **The lag of a coupled union** `A ∪ (B + t)` is `lag A + lag B - D(|A|, |B|) + c - i`, where `c` is the cross-loss `f(A) + f(B) - f(A ∪ (B + t))` and `i` the overlap loss `R 3 (|A| + |B|) - R 3 (|A ∪ (B + t)|)`, the drop of `R 3` caused by the overlap of the two parts (deficient-hosts notes, Lemma 14 (2)). -/
theorem coupled_union_lag (A B : Finset ℤ) (t : ℤ) :
    lag (A ∪ B.image (fun b => b + t)) =
      lag A + lag B - defect A.card B.card + crossLoss A B t - overlapLoss A B t :=
  lag_union A B t

/-- The cross-loss `c` of the coupled-union lag identity is at least `0`. -/
theorem cross_loss_nonneg (A B : Finset ℤ) (t : ℤ) : 0 ≤ crossLoss A B t :=
  crossLoss_nonneg A B t

/-- The overlap loss `i` of the coupled-union lag identity, `R 3 (|A| + |B|) - R 3 (|A ∪ (B + t)|)`, is at least `0`. -/
theorem overlap_loss_nonneg (A B : Finset ℤ) (t : ℤ) : 0 ≤ overlapLoss A B t :=
  overlapLoss_nonneg A B t

/-- **Residue unions with admissible residues are direct sums.** `f(⋃_r (M • A r + r)) = ∑_r f(A r)` (deficient-hosts notes, Lemma 10 (1)). -/
theorem residue_union_direct_sum (M : ℤ) (T : Finset ℤ) (A : ℤ → Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M)
    (hA : Admissible M T) :
    (ResidueUnion M T A).maxAPFreeCard 3 = ∑ r ∈ T, (A r).maxAPFreeCard 3 :=
  maxAPFreeCard_ResidueUnion hM hT hA

/-- **The characterization by admissibility** (first published here). The identity holds for every choice of blocks exactly when the residue set is admissible (free of non-trivial progressions modulo `M`). -/
theorem residue_union_iff_admissible (M : ℤ) (T : Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M) :
    (∀ A : ℤ → Finset ℤ, (ResidueUnion M T A).maxAPFreeCard 3 = ∑ r ∈ T, (A r).maxAPFreeCard 3) ↔
      Admissible M T :=
  maxAPFreeCard_ResidueUnion_iff hM hT

/-- `{0, 1}` is not an admissible pair of residues modulo `2` (first published here). -/
theorem not_admissible_zero_one : ¬ Admissible 2 {0, 1} :=
  not_admissible_zero_one_thm

/-- **The pair criterion** (first published here). A pair of residues is admissible exactly when `M` does not divide `2 (r' - r)`: a singleton (`r = r'`) is always admissible; for distinct residues `r, r'` in `{0, …, M - 1}` with `M > 0`, every pair is admissible when `M` is odd, and when `M` is even exactly the pairs with `|r' - r| = M / 2` are not. -/
theorem admissible_pair_iff (M r r' : ℤ) :
    Admissible M {r, r'} ↔ r = r' ∨ ¬ M ∣ 2 * (r' - r) :=
  admissible_pair_iff_thm r r'

/-- **The lift identity.** `f(lift M T A) = |T| * f(A)` for admissible `T` (deficient-hosts notes, Lemma 10 (2)). -/
theorem lift_identity (M : ℤ) (T A : Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) :
    (lift M T A).maxAPFreeCard 3 = T.card * A.maxAPFreeCard 3 :=
  maxAPFreeCard_lift hM hT hA A

/-- **The lag criterion for a lift.** A lift has positive lag exactly when the interval beats it: `|T| * f(A) < R 3 (|T| * |A|)` (the deficiency of a lift in deficient-hosts notes, Lemma 10 (2), with the lift identity). -/
theorem lag_lift_pos_iff (M : ℤ) (T A : Finset ℤ) (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) :
    0 < lag (lift M T A) ↔ T.card * A.maxAPFreeCard 3 < R 3 (T.card * A.card) :=
  lag_lift_pos_iff_thm hM hT hA A

/-- **Lifts of a fixed host of positive level have positive lag at finitely many sizes only**, by Roth's theorem (deficient-hosts notes, Lemma 10 (2)). -/
theorem lifts_eventually_not_deficient (A : Finset ℤ) (hA : 0 < A.maxAPFreeCard 3) :
    ∃ n₁ : ℕ, ∀ (M : ℤ) (T : Finset ℤ), 0 < M → T ⊆ Ico 0 M → Admissible M T →
      n₁ ≤ (lift M T A).card → ¬ 0 < lag (lift M T A) :=
  lifts_eventually_not_deficient_thm A hA

open scoped Classical in
/-- **The value on a two-sided parity set.** `f(2A ∪ (2B + 1))` is the largest `|W_A| + |W_B|` over free sets under the two cross-constraints (deficient-hosts notes, Lemma 14 (1)). -/
theorem two_sided_parity (A B : Finset ℤ) :
    ((A.image (fun x => 2 * x)) ∪ (B.image (fun y => 2 * y + 1))).maxAPFreeCard 3 =
      (Finset.sup ((A.powerset ×ˢ B.powerset).filter (fun p : Finset ℤ × Finset ℤ =>
        ThreeAPFree ((p.1 : Finset ℤ) : Set ℤ) ∧ ThreeAPFree ((p.2 : Finset ℤ) : Set ℤ) ∧
          ParityOk p.1 p.2)) (fun p => (p.1 : Finset ℤ).card + p.2.card)) :=
  maxAPFreeCard_twoSided A B

/-- **A two-sided parity set is subadditive.** `f(2A ∪ (2B + 1)) ≤ f(A) + f(B)`; the inequality can be strict (`two_sided_not_direct_sum`) (deficient-hosts notes, Lemma 14 (1)). -/
theorem two_sided_le (A B : Finset ℤ) :
    ((A.image (fun x => 2 * x)) ∪ (B.image (fun y => 2 * y + 1))).maxAPFreeCard 3 ≤
      A.maxAPFreeCard 3 + B.maxAPFreeCard 3 :=
  maxAPFreeCard_twoSided_le A B

/-- **The inequality can be strict** (kernel-decided): for `A = B = {0, 1}`, `f({0, 1, 2, 3}) = 3 < 4 = f(A) + f(B)` (the example of deficient-hosts notes, Lemma 14 (1)). -/
theorem two_sided_not_direct_sum :
    (((({0, 1} : Finset ℤ)).image (fun x => 2 * x)) ∪
      (({0, 1} : Finset ℤ)).image (fun y => 2 * y + 1)).maxAPFreeCard 3 = 3 ∧
    (({0, 1} : Finset ℤ)).maxAPFreeCard 3 = 2 :=
  twoSided_not_direct_sum

/-- **The reduced form of a dilated host.** `f(2V ∪ C)` is the largest `|S| + h(S)` over the progression-free subsets `S` of the odd set `C`, where `h(S)` is the largest size of a free subset of `V` that avoids `S` (deficient-hosts notes, Lemma 5). -/
theorem reduced_form (V : Finset ℤ) (C : Finset ℤ) (hC : ∀ c ∈ C, c % 2 = 1) :
    ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 =
      (C.powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ))).sup
        (fun S => S.card + reduced V S) :=
  maxAPFreeCard_reduced V hC

/-- **One centre.** An odd `c` is blocked for `2V` exactly when no maximum free set of `V` avoids it (the sum-blocking criterion of the deficient-hosts notes, after Lemma 6). -/
theorem single_centre_blocked_iff (V : Finset ℤ) (c : ℤ) (hc : c % 2 = 1) :
    ((V.image (fun v => 2 * v)) ∪ {c}).maxAPFreeCard 3 = V.maxAPFreeCard 3 ↔
      (reduced V {c} : ℕ) + 1 ≤ V.maxAPFreeCard 3 :=
  single_centre_blocked_iff_thm V hc

/-- **The pair bound** (first published here). If `f(2V ∪ C) = f(V)`, every centre of `C` is blocked for `2V` and no two distinct centres of `C` leave a free subset of `V` with `f(V) - 1` elements avoiding both. -/
theorem pair_bound (V : Finset ℤ) (C : Finset ℤ) (hC : ∀ c ∈ C, c % 2 = 1)
    (h : ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 = V.maxAPFreeCard 3) :
    (∀ c ∈ C, (reduced V {c} : ℕ) + 1 ≤ V.maxAPFreeCard 3) ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → (reduced V {c, c'} : ℕ) + 2 ≤ V.maxAPFreeCard 3) :=
  pair_bound_thm V hC h

/-- **The clique-cover form of the pair bound** (first published here). Under the hypothesis of the pair bound, if the centres are covered by parts in which every pair is certified (a free subset of `V` with `f(V) - 1` elements avoids the pair), then `|C|` is at most the number of parts. -/
theorem pair_bound_clique_cover (V : Finset ℤ) (C Vert : Finset ℤ) (Parts : Finset (Finset ℤ))
    (hC : ∀ c ∈ C, c % 2 = 1)
    (h : ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 = V.maxAPFreeCard 3)
    (hCV : C ⊆ Vert) (hcover : ∀ c ∈ Vert, ∃ P ∈ Parts, c ∈ P)
    (hcert : ∀ P ∈ Parts, ∀ c ∈ P, ∀ c' ∈ P, c ≠ c' →
      V.maxAPFreeCard 3 ≤ (reduced V {c, c'} : ℕ) + 1) :
    C.card ≤ Parts.card :=
  pair_bound_clique_cover_thm V hC h hCV hcover hcert

/-- **Kernel-decided value.** `G 3 5 = 3` (the public 5-point host `0, 3, 5, 6, 7`). -/
theorem G_three_five : G 3 5 = 3 :=
  G_three_five_thm

/-- **Kernel-decided value.** `R 3 5 = 4`. -/
theorem R_three_five : R 3 5 = 4 :=
  R_three_five_thm

/-- **Kernel-decided value.** `G 3 11 = 5` (the public 11-point host of level `5`). -/
theorem G_three_eleven : G 3 11 = 5 :=
  G_three_eleven_thm

/-- **Kernel-decided value.** `R 3 11 = 6`. -/
theorem R_three_eleven : R 3 11 = 6 :=
  R_three_eleven_thm

/-- **Kernel-decided bound.** `G 3 13 ≤ 6` (the public 13-point host of level `6`). -/
theorem G_three_thirteen_le : G 3 13 ≤ 6 :=
  G_three_thirteen_le_thm

/-- **Kernel-decided value.** `R 3 13 = 7`. -/
theorem R_three_thirteen : R 3 13 = 7 :=
  R_three_thirteen_thm

/-- **Kernel-decided bound.** `G 3 14 ≤ 7` (a 14-point subset of the 16-point host, of level at most `7`). -/
theorem G_three_fourteen_le : G 3 14 ≤ 7 :=
  G_three_fourteen_le_thm

/-- **Kernel-decided value.** `R 3 14 = 8`. -/
theorem R_three_fourteen : R 3 14 = 8 :=
  R_three_fourteen_thm

/-- **Kernel-decided bound.** `G 3 16 ≤ 7` (the public 16-point host of level `7`). -/
theorem G_three_sixteen_le : G 3 16 ≤ 7 :=
  G_three_sixteen_le_thm

/-- **Kernel-decided value.** `R 3 16 = 8`. -/
theorem R_three_sixteen : R 3 16 = 8 :=
  R_three_sixteen_thm

/-- **Five deficient sizes, kernel-decided.** `5`, `11`, `13`, `14` and `16` are deficient: `G 3 N < R 3 N`. -/
theorem deficient_sizes : Deficient 5 ∧ Deficient 11 ∧ Deficient 13 ∧ Deficient 14 ∧ Deficient 16 :=
  deficient_sizes_thm

/-- **The naive doubling law is false** (deficient-hosts notes, Proposition 15): at `N = 2`, `R 3 4 = 3 < 4 = 2 * R 3 2` but `G 3 4 = R 3 4 = 3`. -/
theorem doubling_law_refuted :
    ¬ (∀ N : ℕ, R 3 (2 * N) < 2 * R 3 N → G 3 (2 * N) < R 3 (2 * N)) :=
  doubling_law_refuted_thm

/-- The counterexample `N = 2` to the naive doubling law, spelled out. -/
theorem doubling_law_counterexample_two :
    R 3 (2 * 2) < 2 * R 3 2 ∧ G 3 (2 * 2) = R 3 (2 * 2) :=
  doubling_law_counterexample_two_thm

/-- The second counterexample to the naive doubling law, `N = 4`: `R 3 8 = 4 < 6 = 2 * R 3 4` and `G 3 8 = 4`. -/
theorem doubling_law_counterexample_four :
    R 3 (2 * 4) < 2 * R 3 4 ∧ G 3 (2 * 4) = R 3 (2 * 4) :=
  doubling_law_counterexample_four_thm

/-- **The upstream reading and the parametrized reading of a finite progression agree**: a finite set is a `k`-term progression in the sense of `google-deepmind/formal-conjectures` exactly when it carries an injective list of `k` of its points with constant step. (The bridging lemma of the transfer theorems of version 0.4.0; `int_proxy` records their provenance.) -/
theorem isAPOfLength_iff_isAPParam.{u} {α : Type u} [AddCommMonoid α] [DecidableEq α] (U : Finset α) (k : ℕ) :
    ((U : Set α)).IsAPOfLength k ↔ IsAPParam U k :=
  isAPOfLength_iff_isAPParam_thm U k

/-- **An injective homomorphism of abelian groups never changes a level**: for every `k`, the image of `s` under `f` has the same `maxAPFreeCard k` as `s`. (The invariance of the level under an embedding is elementary; its Lean proof belongs to the transfer theorems of version 0.4.0, see `int_proxy`.) -/
theorem maxAPFreeCard_image_of_injective_addMonoidHom.{u, v} {V : Type u} {W : Type v} [AddCommGroup V] [AddCommGroup W] (f : V →+ W)
    (hf : Function.Injective f) (s : Finset V) (k : ℕ) :
    (s.map (⟨f, hf⟩ : V ↪ W)).maxAPFreeCard k = s.maxAPFreeCard k :=
  maxAPFreeCard_image_of_injective_addMonoidHom_thm f hf s k

/-- **Integer proxies in characteristic zero.** Every finite set `s` of a vector space over `ℚ` (so of `ℚ`, `ℝ`, `ℂ`, `ℚ^n`, …) has an *integer proxy*: a set `t` of integers with `t.card = s.card` and `t.maxAPFreeCard k = s.maxAPFreeCard k` for every `k` at once. The reduction is classical and is not claimed as new: finite sets of reals are sent to sets of integers without changing their pattern of progressions by taking coordinates in a basis over `ℚ`, clearing denominators and packing the coordinates into one integer (a Freiman-type embedding, in the spirit of Riddell (1969), who states the function for sets of real numbers). What this repository adds is the Lean 4 proof on the upstream definitions; no earlier Lean 4 formalization of it was found on 25 December 2026 in the sources checked (see the README). -/
theorem int_proxy.{u} {V : Type u} [AddCommGroup V] [Module ℚ V] (s : Finset V) :
    ∃ t : Finset ℤ, t.card = s.card ∧ ∀ k : ℕ, t.maxAPFreeCard k = s.maxAPFreeCard k :=
  int_proxy_thm s

/-- **The integer guarantee is the guarantee of every vector space over `ℚ`**. For every finite set `s` of `N` points of reals (or of any vector space over `ℚ`), `G k N ≤ s.maxAPFreeCard k`: every such set contains `G k N` points without a `k`-term progression. (The consequence of the classical integer-proxy reduction `int_proxy` for the function of Riddell (1969); not claimed as new.) -/
theorem G_le_maxAPFreeCard.{u} {V : Type u} [AddCommGroup V] [Module ℚ V] (k N : ℕ) (s : Finset V) (hs : s.card = N) :
    G k N ≤ s.maxAPFreeCard k :=
  G_le_maxAPFreeCard_thm k N s hs

/-- **The uniform bound of version 0.2.0 holds for sets of reals**: every set of `N` reals contains at least `(1242209 / 5120000) * R 3 N` points without a 3-term progression (the bound of version 0.2.0, transferred along the integer proxy `int_proxy`). -/
theorem uniform_real (N : ℕ) (s : Finset ℝ) (hs : s.card = N) :
    1242209 * R 3 N ≤ 5120000 * s.maxAPFreeCard 3 :=
  uniform_real_thm N s hs

/-- **Riddell's real-valued function is `Erdos201.G`**. `Gr k N`, the sharp guarantee for sets of `N` reals (the reading of Riddell (1969)), equals `G k N` for all `k` and `N`: the integer statement of `google-deepmind/formal-conjectures` is the real-valued statement of the literature. The equality of the two readings is classical and is not claimed as new here; the Lean 4 proof is this repository's (no earlier Lean 4 formalization was found on 25 December 2026 in the sources checked, see the README). -/
theorem Gr_eq_G (k N : ℕ) : Gr k N = G k N :=
  Gr_eq_G_thm k N

end Erdos201

end
