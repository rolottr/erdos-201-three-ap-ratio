module

public import Erdos201.Unions
public import Mathlib.Data.Int.ModEq

/-!
# Residue unions and lifts

The *deficient-hosts notes* are `docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` (version 0.1.0).

Fix a modulus `M > 0`. For blocks `A r` of integers and a finite set of residues `T ⊆ {0, …, M - 1}`,
the *residue union* `ResidueUnion M T A` is the set of the elements `M * a + r` with `r ∈ T` and
`a ∈ A r`; the *lift* `lift M T A` is the special case of one block `A` in every residue class.

* `Admissible M T` says that the congruence `r₁ + r₃ ≡ 2 r₂ [ZMOD M]` has no other solution in
  `T` than `r₁ = r₂ = r₃`.
* **Residue unions are direct sums** (`maxAPFreeCard_ResidueUnion`, Lemma 10 (1) of the
  deficient-hosts notes): for admissible `T`,
  `f(ResidueUnion M T A) = ∑ r ∈ T, f(A r)`. A progression in the union lies in one layer.
* **The characterization** (`maxAPFreeCard_ResidueUnion_iff`): the identity holds for *every*
  choice of blocks exactly when `T` is admissible. For an inadmissible `T` the blocks `{e, 0}`,
  `{0}`, `{0}` (with `M e = 2 r₂ - r₁ - r₃`) produce a progression across the layers. The
  characterization is not in the deficient-hosts notes; it is first published here.
* **The lift identity** (`maxAPFreeCard_lift`, Lemma 10 (2) of the deficient-hosts notes):
  `f(lift M T A) = |T| * f(A)`, and the lift has positive lag exactly when
  `|T| * f(A) < R 3 (|T| * |A|)` (`lag_lift_pos_iff_thm`).
* A pair `{r, r'}` is admissible exactly when `r = r'` or `M ∤ 2 (r' - r)`
  (`admissible_pair_iff_thm`); in particular `{0, 1}` is not admissible modulo `2`
  (`not_admissible_zero_one_thm`). The pair criterion and this example are not in the
  deficient-hosts notes; they are first published here.
-/

@[expose] public section

namespace Erdos201
open Finset

variable {M : ℤ} {T : Finset ℤ}

/-- A set of residues `T` is admissible modulo `M` when the only solution of
`r₁ + r₃ ≡ 2 r₂ [ZMOD M]` with `r₁, r₂, r₃ ∈ T` is `r₁ = r₂ = r₃`. -/
def Admissible (M : ℤ) (T : Finset ℤ) : Prop :=
  ∀ ⦃r₁⦄, r₁ ∈ T → ∀ ⦃r₂⦄, r₂ ∈ T → ∀ ⦃r₃⦄, r₃ ∈ T → r₁ + r₃ ≡ 2 * r₂ [ZMOD M] → r₁ = r₂ ∧ r₂ = r₃

/-- The residue union of the blocks `A r` in the residue classes `r ∈ T` modulo `M`: the elements
`M * a + r` with `a ∈ A r`. -/
def ResidueUnion (M : ℤ) (T : Finset ℤ) (A : ℤ → Finset ℤ) : Finset ℤ :=
  T.biUnion fun r => (A r).image fun a => M * a + r

/-- The lift of the host `A` by the residues `T`: the block `A` in every residue class of `T`. -/
def lift (M : ℤ) (T A : Finset ℤ) : Finset ℤ :=
  T.biUnion fun r => A.image fun a => M * a + r

/-! ### Layers -/

theorem mem_ResidueUnion {x : ℤ} :
    x ∈ ResidueUnion M T A ↔ ∃ r ∈ T, ∃ a ∈ A r, x = M * a + r := by
  constructor
  · intro hx
    obtain ⟨r, hr, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
    exact ⟨r, hr, a, ha, rfl⟩
  · rintro ⟨r, hr, a, ha, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

theorem mem_lift {x : ℤ} : x ∈ lift M T A ↔ ∃ r ∈ T, ∃ a ∈ A, x = M * a + r := by
  constructor
  · intro hx
    obtain ⟨r, hr, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
    exact ⟨r, hr, a, ha, rfl⟩
  · rintro ⟨r, hr, a, ha, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩

theorem lift_def (M : ℤ) (T A : Finset ℤ) : lift M T A = ResidueUnion M T fun _ => A := rfl

/-- Two residues of `{0, …, M - 1}` that are congruent modulo `M` are equal. -/
theorem eq_of_modEq_of_mem_Ico {r r' : ℤ} (hr : r ∈ Ico 0 M) (hr' : r' ∈ Ico 0 M)
    (h : r ≡ r' [ZMOD M]) : r = r' := by
  rw [Finset.mem_Ico] at hr hr'
  rw [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hr'.1 hr'.2] at h
  exact h

/-- The layers of a residue union with residues in `{0, …, M - 1}` are pairwise disjoint. -/
theorem layers_pairwiseDisjoint (hT : T ⊆ Ico 0 M) (A : ℤ → Finset ℤ) :
    (T : Set ℤ).PairwiseDisjoint (fun r => (A r).image fun a => M * a + r) := by
  intro r₁ hr₁ r₂ hr₂ hne
  refine Finset.disjoint_left.mpr ?_
  intro x hx₁ hx₂
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨a₂, ha₂, hx₂⟩ := Finset.mem_image.mp hx₂
  have hcong : r₁ ≡ r₂ [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    have hd : r₂ - r₁ = M * (a₁ - a₂) := by
      rw [mul_sub]
      linarith [hx₂]
    exact hd.symm ▸ dvd_mul_right M (a₁ - a₂)
  exact hne (eq_of_modEq_of_mem_Ico (hT (Finset.mem_coe.mp hr₁)) (hT (Finset.mem_coe.mp hr₂)) hcong)

/-- The cardinality of a residue union is the sum of the cardinalities of its layers. -/
theorem card_ResidueUnion (hT : T ⊆ Ico 0 M) (A : ℤ → Finset ℤ) :
    (ResidueUnion M T A).card = ∑ r ∈ T, ((A r).image fun a => M * a + r).card :=
  Finset.card_biUnion (layers_pairwiseDisjoint hT A)

theorem card_image_layer (hM : M ≠ 0) (A : Finset ℤ) (r : ℤ) :
    ((A.image fun a => M * a + r).card) = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hM (add_right_cancel h))

/-- On a layer, the map `x ↦ (x - r) / M` is a left inverse of `a ↦ M * a + r`. -/
theorem mul_ediv_add_cancel (hM : M ≠ 0) {x : ℤ} {A : Finset ℤ} {r : ℤ}
    (hx : x ∈ A.image fun a => M * a + r) : M * ((x - r) / M) + r = x := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  rw [show M * a + r - r = M * a by ring, Int.mul_ediv_cancel_left _ hM]

/-- A progression-free subset of a layer has at most the level of the block. -/
theorem card_inter_layer_le (hM : M ≠ 0) {W A : Finset ℤ} {r : ℤ}
    (hfree : ThreeAPFree ((W ∩ (A.image fun a => M * a + r) : Finset ℤ) : Set ℤ)) :
    (W ∩ (A.image fun a => M * a + r)).card ≤ A.maxAPFreeCard 3 := by
  classical
  have hφinj : Function.Injective (fun a : ℤ => M * a + r) :=
    fun _ _ h => mul_left_cancel₀ hM (add_right_cancel h)
  have himg : ((W ∩ (A.image fun a => M * a + r)).image fun x => (x - r) / M).image
      (fun a => M * a + r) = W ∩ (A.image fun a => M * a + r) := by
    rw [Finset.image_image]
    refine (Finset.image_congr fun z hz =>
      mul_ediv_add_cancel hM (Finset.mem_inter.mp hz).2).trans Finset.image_id
  have hBA : (W ∩ (A.image fun a => M * a + r)).image (fun x => (x - r) / M) ⊆ A := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp ((Finset.mem_inter.mp hx).2)
    have hxa' : x = M * a + r := hxa.symm
    rw [show x - r = M * a by linarith [hxa'], Int.mul_ediv_cancel_left _ hM]
    exact ha
  have hfreeB : ThreeAPFree (((W ∩ (A.image fun a => M * a + r)).image
      (fun x => (x - r) / M) : Finset ℤ) : Set ℤ) := by
    refine (ThreeAPFree_image_iff hφinj ?_).mp ?_
    · intro x y z
      constructor
      · intro h
        exact mul_left_cancel₀ hM (by linarith [h])
      · intro h
        linear_combination M * h
    · rw [himg]
      exact hfree
  have h1 := card_le_maxAPFreeCard hBA ((isAPOfLengthFree_three_iff _).mpr hfreeB)
  have h2 : (W ∩ (A.image fun a => M * a + r)).card =
      ((W ∩ (A.image fun a => M * a + r)).image fun x => (x - r) / M).card := by
    conv_lhs => rw [← himg]
    rw [Finset.card_image_of_injective _ hφinj]
  rw [h2]
  exact h1

/-! ### Residue unions are direct sums for admissible residues -/

/-- A progression in a residue union with admissible residues lies in one layer. -/
theorem ResidueUnion.ap (hA : Admissible M T) {x y z : ℤ}
    (hx : x ∈ ResidueUnion M T A) (hy : y ∈ ResidueUnion M T A) (hz : z ∈ ResidueUnion M T A)
    (heq : x + z = 2 * y) :
    ∃ r ∈ T, ∃ a₁ ∈ A r, ∃ a₂ ∈ A r, ∃ a₃ ∈ A r,
      x = M * a₁ + r ∧ y = M * a₂ + r ∧ z = M * a₃ + r := by
  obtain ⟨r₁, hr₁, a₁, ha₁, rfl⟩ := mem_ResidueUnion.mp hx
  obtain ⟨r₂, hr₂, a₂, ha₂, rfl⟩ := mem_ResidueUnion.mp hy
  obtain ⟨r₃, hr₃, a₃, ha₃, rfl⟩ := mem_ResidueUnion.mp hz
  have hkey : M * (a₁ + a₃) = M * (2 * a₂) + (2 * r₂ - r₁ - r₃) := by
    rw [mul_add]
    linarith [heq]
  have hcong : r₁ + r₃ ≡ 2 * r₂ [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a₁ + a₃ - 2 * a₂, by linarith [hkey]⟩
  obtain ⟨he1, he2⟩ := hA hr₁ hr₂ hr₃ hcong
  subst he2
  subst he1
  exact ⟨r₁, hr₁, a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl, rfl, rfl⟩

/-- **A residue union with admissible residues is a direct sum**
(Lemma 10 (1) of the deficient-hosts notes). -/
theorem maxAPFreeCard_ResidueUnion (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) :
    (ResidueUnion M T A).maxAPFreeCard 3 = ∑ r ∈ T, (A r).maxAPFreeCard 3 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW, hcW, hfW⟩ := maxAPFreeCard_attained (ResidueUnion M T A)
    have hsplit : W = T.biUnion (fun r => W ∩ ((A r).image fun a => M * a + r)) := by
      ext x
      simp only [mem_biUnion, mem_inter]
      constructor
      · intro hx
        obtain ⟨r, hr, hx'⟩ := mem_ResidueUnion.mp (hW hx)
        obtain ⟨a, ha, rfl⟩ := hx'
        exact ⟨r, hr, hx, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
      · rintro ⟨r, hr, hx, _⟩
        exact hx
    have hdis : (T : Set ℤ).PairwiseDisjoint
        (fun r => W ∩ ((A r).image fun a => M * a + r)) := fun r₁ hr₁ r₂ hr₂ hne =>
      ((layers_pairwiseDisjoint hT A) hr₁ hr₂ hne).mono inter_subset_right inter_subset_right
    rw [← hcW, hsplit, Finset.card_biUnion hdis]
    refine Finset.sum_le_sum fun r hr => ?_
    exact card_inter_layer_le (ne_of_gt hM)
      (hfW.mono (Finset.coe_subset.mpr inter_subset_left))
  · have hex : ∀ r : ℤ, ∃ W ⊆ A r, W.card = (A r).maxAPFreeCard 3 ∧ ThreeAPFree (W : Set ℤ) :=
      fun r => maxAPFreeCard_attained (A r)
    choose W hW hcard hfree using hex
    have hsub : (T.biUnion fun r => (W r).image fun a => M * a + r) ⊆ ResidueUnion M T A := by
      intro x hx
      obtain ⟨r, hr, hx'⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.image_subset_image (hW r) hx'⟩
    have hfreeU : ThreeAPFree (((T.biUnion fun r => (W r).image fun a => M * a + r) :
        Finset ℤ) : Set ℤ) := by
      intro x hx y hy z hz heq
      have hx' : x ∈ ResidueUnion M T W := hx
      have hy' : y ∈ ResidueUnion M T W := hy
      have hz' : z ∈ ResidueUnion M T W := hz
      obtain ⟨r, hr, a₁, ha₁, a₂, ha₂, a₃, ha₃, hxa, hya, hza⟩ :=
        ResidueUnion.ap hA hx' hy' hz' (by linarith [heq])
      have hM' : M * (a₁ + a₃) = M * (2 * a₂) := by
        rw [mul_add]
        linarith [heq]
      have hkey : a₁ + a₃ = 2 * a₂ := mul_left_cancel₀ (ne_of_gt hM) hM'
      have ha12 : a₁ = a₂ := hfree r (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂)
        (Finset.mem_coe.mpr ha₃) (by linarith [hkey])
      rw [hxa, hya, ha12]
    have hcardU := card_le_maxAPFreeCard hsub ((isAPOfLengthFree_three_iff _).mpr hfreeU)
    have hdis : (T : Set ℤ).PairwiseDisjoint (fun r => (W r).image fun a => M * a + r) :=
      layers_pairwiseDisjoint hT W
    rw [Finset.card_biUnion hdis] at hcardU
    simp only [card_image_layer (ne_of_gt hM)] at hcardU
    refine le_trans ?_ hcardU
    exact Finset.sum_le_sum fun r hr => by rw [hcard r]

/-! ### The characterization -/

/-- The blocks of the counterexample to the converse: `{e, 0}` in the class `r₁`, `{0}` in the
classes `r₂` and `r₃`, and `∅` elsewhere. -/
def counterBlocks (e r₁ r₂ r₃ : ℤ) : ℤ → Finset ℤ :=
  fun i => if i = r₁ then {e, 0} else if i = r₂ ∨ i = r₃ then {0} else ∅

/-- Every block of `counterBlocks` has at most two elements. -/
theorem counterBlocks_small (e r₁ r₂ r₃ : ℤ) (i : ℤ) :
    (counterBlocks e r₁ r₂ r₃ i).card ≤ 2 := by
  unfold counterBlocks
  split_ifs
  · exact Finset.card_le_two
  · simp
  · simp

/-- `0` lies in every block of `counterBlocks` that meets `{r₁, r₂, r₃}`. -/
theorem mem_counterBlocks_zero (e r₁ r₂ r₃ : ℤ) {i : ℤ} (hi : i ∈ ({r₁, r₂, r₃} : Finset ℤ)) :
    0 ∈ counterBlocks e r₁ r₂ r₃ i := by
  unfold counterBlocks
  split_ifs
  · simp
  · simp
  · exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp_all

/-- **Residue unions are direct sums for all choices of blocks exactly for admissible residue
sets.** -/
theorem maxAPFreeCard_ResidueUnion_iff (hM : 0 < M) (hT : T ⊆ Ico 0 M) :
    (∀ A : ℤ → Finset ℤ, (ResidueUnion M T A).maxAPFreeCard 3 = ∑ r ∈ T, (A r).maxAPFreeCard 3) ↔
      Admissible M T := by
  constructor
  · intro h
    by_contra hna
    unfold Admissible at hna
    push Not at hna
    obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hcong, hne⟩ := hna
    have hdvd : M ∣ 2 * r₂ - r₁ - r₃ := by
      have h := Int.modEq_iff_dvd.mp hcong
      convert h using 1
      ring
    obtain ⟨e, heM⟩ : ∃ e, M * e = 2 * r₂ - r₁ - r₃ :=
      ⟨(2 * r₂ - r₁ - r₃) / M, Int.mul_ediv_cancel' hdvd⟩
    have hx : M * e + r₁ ∈ ResidueUnion M T (counterBlocks e r₁ r₂ r₃) := by
      refine mem_ResidueUnion.mpr ⟨r₁, hr₁, e, ?_, rfl⟩
      unfold counterBlocks
      simp
    have hy : M * 0 + r₂ ∈ ResidueUnion M T (counterBlocks e r₁ r₂ r₃) :=
      mem_ResidueUnion.mpr ⟨r₂, hr₂, 0, mem_counterBlocks_zero _ _ _ _
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))), rfl⟩
    have hz : M * 0 + r₃ ∈ ResidueUnion M T (counterBlocks e r₁ r₂ r₃) :=
      mem_ResidueUnion.mpr ⟨r₃, hr₃, 0, mem_counterBlocks_zero _ _ _ _
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr rfl))))), rfl⟩
    have hr23 : r₂ ≠ r₃ := by
      intro hc
      subst hc
      have hd' : M ∣ r₂ - r₁ := by
        obtain ⟨k, hk⟩ := hdvd
        exact ⟨k, by linarith [hk]⟩
      have h13 : r₁ = r₂ :=
        eq_of_modEq_of_mem_Ico (hT hr₁) (hT hr₃) (Int.modEq_iff_dvd.mpr hd')
      exact hne h13 rfl
    have heq : M * e + r₁ + (M * 0 + r₃) = 2 * (M * 0 + r₂) := by
      rw [mul_zero, zero_add, zero_add]
      linarith [heM]
    have hxy : M * e + r₁ ≠ M * 0 + r₂ := by
      rw [mul_zero, zero_add]
      intro hc
      have h1 : M * e = r₂ - r₁ := by linarith [hc]
      rw [heM] at h1
      have h23 : r₂ = r₃ := by linarith [h1]
      exact hr23 h23
    have hnotfree : ¬ ThreeAPFree ((ResidueUnion M T (counterBlocks e r₁ r₂ r₃) : Set ℤ)) := by
      intro hfreeU
      exact hxy (hfreeU (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz)
        (by linarith [heq]))
    have hle : (ResidueUnion M T (counterBlocks e r₁ r₂ r₃)).maxAPFreeCard 3 <
        (ResidueUnion M T (counterBlocks e r₁ r₂ r₃)).card := by
      obtain ⟨W, hW, hcW, hfW⟩ := maxAPFreeCard_attained _
      rw [← hcW]
      by_contra hcon
      have hWU : W = ResidueUnion M T (counterBlocks e r₁ r₂ r₃) :=
        Finset.eq_of_subset_of_card_le hW (by omega)
      rw [hWU] at hfW
      exact hnotfree hfW
    have hcardU : (ResidueUnion M T (counterBlocks e r₁ r₂ r₃)).card =
        ∑ r ∈ T, (counterBlocks e r₁ r₂ r₃ r).maxAPFreeCard 3 := by
      rw [card_ResidueUnion hT _]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [card_image_layer (ne_of_gt hM), maxAPFreeCard_of_card_le_two (counterBlocks_small _ _ _ _ r)]
    rw [h (counterBlocks e r₁ r₂ r₃), hcardU] at hle
    exact lt_irrefl _ hle
  · intro h A
    exact maxAPFreeCard_ResidueUnion hM hT h

/-! ### Lifts -/

/-- **The lift identity** (Lemma 10 (2) of the deficient-hosts notes).
`f(lift M T A) = |T| * f(A)` for admissible `T`. -/
theorem maxAPFreeCard_lift (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) (A : Finset ℤ) :
    (lift M T A).maxAPFreeCard 3 = T.card * A.maxAPFreeCard 3 := by
  rw [lift_def, maxAPFreeCard_ResidueUnion hM hT hA, Finset.sum_const]
  rw [smul_eq_mul, mul_comm]

theorem card_lift (hM : 0 < M) (hT : T ⊆ Ico 0 M) (A : Finset ℤ) :
    (lift M T A).card = T.card * A.card := by
  classical
  unfold lift
  rw [Finset.card_biUnion (layers_pairwiseDisjoint hT fun _ => A)]
  simp only [card_image_layer (ne_of_gt hM), Finset.sum_const, smul_eq_mul]

/-- **A lift is a deficient host exactly when the interval beats it**: with `N = |A|`, the lift
has `|T| * N` points and level `|T| * f(A)`, so its lag is positive exactly when
`|T| * f(A) < R 3 (|T| * N)`. -/
theorem lag_lift_pos_iff_thm (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) (A : Finset ℤ) :
    0 < lag (lift M T A) ↔ T.card * A.maxAPFreeCard 3 < R 3 (T.card * A.card) := by
  rw [lag_pos_iff, card_lift hM hT A, maxAPFreeCard_lift hM hT hA A]

/-- A lift beaten by the interval is a deficient size. -/
theorem deficient_of_lift (hM : 0 < M) (hT : T ⊆ Ico 0 M) (hA : Admissible M T) (A : Finset ℤ)
    (h : T.card * A.maxAPFreeCard 3 < R 3 (T.card * A.card)) : Deficient (lift M T A).card :=
  deficient_of_pos_lag ((lag_lift_pos_iff_thm hM hT hA A).mpr h)

/-! ### Pairs of residues -/

theorem admissible_singleton (M : ℤ) (r : ℤ) : Admissible M {r} := by
  intro r₁ hr₁ r₂ hr₂ r₃ hr₃ _
  simp only [Finset.mem_singleton] at hr₁ hr₂ hr₃
  exact ⟨hr₁.trans hr₂.symm, hr₂.trans hr₃.symm⟩

/-- **The pair criterion: a pair of residues is admissible exactly when `M` does not divide
`2 (r' - r)`.** For distinct residues `r, r'` in `{0, …, M - 1}` with `M > 0`: every pair is
admissible when `M` is odd, and when `M` is even exactly the pairs with `r' - r = M / 2` are
not (the pair with `r' - r = -M / 2` is the same pair). -/
theorem admissible_pair_iff_thm (r r' : ℤ) :
    Admissible M {r, r'} ↔ r = r' ∨ ¬ M ∣ 2 * (r' - r) := by
  have key1 : M ∣ r' - r → M ∣ 2 * (r' - r) := by
    intro h
    have h2 := dvd_mul_of_dvd_left h 2
    ring_nf at h2 ⊢
    exact h2
  have key2 : M ∣ 2 * (r - r') → M ∣ 2 * (r' - r) := by
    intro h
    have h2 := dvd_neg.mpr h
    ring_nf at h2 ⊢
    exact h2
  constructor
  · intro h
    by_cases hrr : r = r'
    · exact Or.inl hrr
    · refine Or.inr fun hdvd => ?_
      have hcong : r' + r' ≡ 2 * r [ZMOD M] := by
        rw [Int.modEq_iff_dvd]
        have h2 := dvd_neg.mpr hdvd
        ring_nf at h2 ⊢
        exact h2
      have := h (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl)))
        (Finset.mem_insert.mpr (Or.inl rfl))
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))) hcong
      exact hrr this.1.symm
  · rintro (rfl | hdvd) r₁ hr₁ r₂ hr₂ r₃ hr₃ hcong
    · have hall : ∀ i ∈ ({r, r} : Finset ℤ), i = r := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h
        · exact h
        · exact h
      exact ⟨(hall r₁ hr₁).trans (hall r₂ hr₂).symm, (hall r₂ hr₂).trans (hall r₃ hr₃).symm⟩
    · have hd : M ∣ 2 * r₂ - (r₁ + r₃) := Int.modEq_iff_dvd.mp hcong
      have hval : ∀ i ∈ ({r, r'} : Finset ℤ), i = r ∨ i = r' := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact hi
      -- write every residue as `r + e * (r' - r)` with `e ∈ {0, 1}`
      have hf : ∀ i ∈ ({r, r'} : Finset ℤ), ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ i = r + e * (r' - r) := by
        intro i hi
        rcases hval i hi with h | h
        · exact ⟨0, Or.inl rfl, by simp [h]⟩
        · exact ⟨1, Or.inr rfl, by simp [h]⟩
      obtain ⟨e₁, he₁, hr₁'⟩ := hf r₁ hr₁
      obtain ⟨e₂, he₂, hr₂'⟩ := hf r₂ hr₂
      obtain ⟨e₃, he₃, hr₃'⟩ := hf r₃ hr₃
      have hd' : M ∣ (2 * e₂ - e₁ - e₃) * (r' - r) := by
        rw [hr₁', hr₂', hr₃'] at hd
        ring_nf at hd ⊢
        exact hd
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> rcases he₃ with rfl | rfl
      · rw [hr₁', hr₂', hr₃']
        simp
      · exfalso
        exact hdvd (key1 (dvd_neg.mp (by ring_nf at hd' ⊢; exact hd')))
      · exfalso
        exact hdvd (by ring_nf at hd' ⊢; exact hd')
      · exfalso
        exact hdvd (key1 (by ring_nf at hd' ⊢; exact hd'))
      · exfalso
        exact hdvd (key1 (dvd_neg.mp (by ring_nf at hd' ⊢; exact hd')))
      · exfalso
        exact hdvd (dvd_neg.mp (by ring_nf at hd' ⊢; exact hd'))
      · exfalso
        exact hdvd (key1 (by ring_nf at hd' ⊢; exact hd'))
      · rw [hr₁', hr₂', hr₃']
        simp

/-- **`{0, 1}` is not admissible modulo `2`.** -/
theorem not_admissible_zero_one_thm : ¬ Admissible 2 {0, 1} := by
  rw [admissible_pair_iff_thm]
  simp

end Erdos201

end
