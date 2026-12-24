module

public import Erdos201.Pinned
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination

/-!
# Free subsets: the basic API of `maxAPFreeCard 3`

For a finite set `A` of integers, `A.maxAPFreeCard 3` is the largest size of a subset without a
3-term arithmetic progression, written `f(A)` below. This module is the
interface the structural modules are written against:

* `maxAPFreeCard_three`: `maxAPFreeCard 3` is Mathlib's `addRothNumber`, so `ThreeAPFree` is the
  project's notion of a progression-free set (`Pinned.lean` had already proved the equivalence);
* `maxAPFreeCard_attained`: the maximum is attained by a subset;
* `maxAPFreeCard_image_affine`: `f(k • A + b) = f(A)` for `k ≠ 0` (affine invariance);
* the interval facts about `R 3`: monotonicity, translation invariance, and subadditivity
  `R 3 (N + M) ≤ R 3 N + R 3 M`.
-/

@[expose] public section

namespace Erdos201
open Finset

/-! ### The bridge to Mathlib's Roth number -/

section Roth
variable {A W : Finset ℤ}

/-- `maxAPFreeCard 3` is Mathlib's additive Roth number. -/
theorem maxAPFreeCard_three (A : Finset ℤ) : A.maxAPFreeCard 3 = addRothNumber A := by
  classical
  refine le_antisymm ?_ ?_
  · unfold Finset.maxAPFreeCard
    refine Finset.sup_le ?_
    intro W hW
    obtain ⟨hWA, hfree⟩ := Finset.mem_filter.mp hW
    have hWA' : W ⊆ A := Finset.mem_powerset.mp hWA
    have hR : addRothNumber A =
        Nat.findGreatest (fun m => ∃ t ⊆ A, t.card = m ∧ ThreeAPFree (t : Set ℤ)) A.card := rfl
    rw [hR]
    exact Nat.le_findGreatest (card_le_card hWA')
      ⟨W, hWA', rfl, (isAPOfLengthFree_three_iff _).mp hfree⟩
  · obtain ⟨W, hW, hcard, hfree⟩ := addRothNumber_spec A
    rw [← hcard]
    exact card_le_maxAPFreeCard hW ((isAPOfLengthFree_three_iff _).mpr hfree)

/-- The largest progression-free subset is attained. -/
theorem maxAPFreeCard_attained (A : Finset ℤ) :
    ∃ W ⊆ A, W.card = A.maxAPFreeCard 3 ∧ ThreeAPFree (W : Set ℤ) := by
  rw [maxAPFreeCard_three]
  exact addRothNumber_spec A

theorem maxAPFreeCard_mono (h : A ⊆ W) : A.maxAPFreeCard 3 ≤ W.maxAPFreeCard 3 := by
  rw [maxAPFreeCard_three, maxAPFreeCard_three]
  exact addRothNumber.monotone h

theorem maxAPFreeCard_le_card (A : Finset ℤ) : A.maxAPFreeCard 3 ≤ A.card := by
  rw [maxAPFreeCard_three]
  exact addRothNumber_le A

theorem maxAPFreeCard_empty : (∅ : Finset ℤ).maxAPFreeCard 3 = 0 := by simp [Finset.maxAPFreeCard]

end Roth

/-! ### Images under maps that preserve progressions -/

section Image
variable {α β : Type*} [AddCommMonoid α] [AddCommMonoid β] [DecidableEq α] [DecidableEq β]
  {s : Finset α} {φ : α → β}

omit [DecidableEq α] in
/-- An injective map that preserves and reflects the relation `x + z = y + y` takes
progression-free sets to progression-free sets and back. -/
theorem ThreeAPFree_image_iff (hφ : Function.Injective φ)
    (H : ∀ x y z : α, φ x + φ z = φ y + φ y ↔ x + z = y + y) {W : Finset α} :
    ThreeAPFree ((W.image φ : Finset β) : Set β) ↔ ThreeAPFree (W : Set α) := by
  constructor
  · intro h x hx y hy z hz heq
    have hx' : φ x ∈ ((W.image φ : Finset β) : Set β) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
    have hy' : φ y ∈ ((W.image φ : Finset β) : Set β) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)
    have hz' : φ z ∈ ((W.image φ : Finset β) : Set β) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)
    exact hφ (h hx' hy' hz' ((H x y z).mpr heq))
  · intro h x hx y hy z hz heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    rw [h ha hb hc ((H a b c).mp heq)]

/-- The Roth number is invariant under an injective map that preserves and reflects
`x + z = y + y`. -/
theorem addRothNumber_image (hφ : Function.Injective φ)
    (H : ∀ x y z : α, φ x + φ z = φ y + φ y ↔ x + z = y + y) (s : Finset α) :
    addRothNumber (s.image φ) = addRothNumber s := by
  refine le_antisymm ?_ ?_
  · obtain ⟨V, hV, hcard, hfree⟩ := addRothNumber_spec (s.image φ)
    have hvr : ∀ v ∈ V, v ∈ Set.range φ := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hV hv)
      exact ⟨a, rfl⟩
    set f : β → α := Function.invFun φ with hf
    have hfs : ∀ v ∈ V, φ (f v) = v := fun v hv => Function.invFun_eq (hvr v hv)
    have himg : (V.image f).image φ = V := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun v hv => hfs v hv).trans Finset.image_id
    have hWs : V.image f ⊆ s := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨a', ha', hva'⟩ := Finset.mem_image.mp (hV hv)
      have : f v = a' := hφ ((hfs v hv).trans hva'.symm)
      exact this ▸ ha'
    have hfree' : ThreeAPFree ((V.image f : Finset α) : Set α) := by
      refine (ThreeAPFree_image_iff hφ H).mp ?_
      rw [himg]
      exact hfree
    rw [← hcard, ← himg, Finset.card_image_of_injective _ hφ]
    exact hfree'.le_addRothNumber hWs
  · obtain ⟨W, hW, hcard, hfree⟩ := addRothNumber_spec s
    have hfree' : ThreeAPFree ((W.image φ : Finset β) : Set β) :=
      (ThreeAPFree_image_iff hφ H).mpr hfree
    have h2 : (W.image φ).card = W.card := Finset.card_image_of_injective _ hφ
    rw [← hcard, ← h2]
    exact hfree'.le_addRothNumber (Finset.image_subset_image hW)

end Image

/-! ### Affine invariance -/

section Affine
variable (A : Finset ℤ) (k b : ℤ)

/-- **Affine invariance of `f`.** For `k ≠ 0`, `f(k • A + b) = f(A)`. -/
theorem maxAPFreeCard_image_affine (hk : k ≠ 0) :
    (A.image fun x => k * x + b).maxAPFreeCard 3 = A.maxAPFreeCard 3 := by
  rw [maxAPFreeCard_three, maxAPFreeCard_three]
  refine addRothNumber_image (hφ := fun x y h => ?_) (H := fun x y z => ?_) A
  · have h' : k * x = k * y := by linarith [h]
    exact mul_left_cancel₀ hk h'
  · constructor
    · intro h
      have h' : k * x + k * z = k * y + k * y := by linarith [h]
      have h'' : k * (x + z) = k * (y + y) := by rw [mul_add, mul_add]; exact h'
      have := mul_left_cancel₀ hk h''
      linarith
    · intro h
      linear_combination k * h

/-- Translation: `f(A + b) = f(A)`. -/
theorem maxAPFreeCard_image_add (b : ℤ) :
    (A.image fun x => x + b).maxAPFreeCard 3 = A.maxAPFreeCard 3 := by
  have := maxAPFreeCard_image_affine A 1 b one_ne_zero
  simpa [mul_one] using this

/-- Dilation: `f(k • A) = f(A)` for `k ≠ 0`. -/
theorem maxAPFreeCard_image_mul (hk : k ≠ 0) :
    (A.image fun x => k * x).maxAPFreeCard 3 = A.maxAPFreeCard 3 := by
  simpa using maxAPFreeCard_image_affine A k 0 hk

end Affine

/-! ### The interval: facts about `R 3` -/

section R

theorem R_three_eq (N : ℕ) : R 3 N = (Icc (1 : ℤ) N).maxAPFreeCard 3 := rfl

theorem R_three_mono : Monotone (R 3) := fun _ _ hab =>
  maxAPFreeCard_mono (Finset.Icc_subset_Icc le_rfl (Nat.cast_le.mpr hab))

/-- A progression-free subset of `{1, …, N}` gives a lower bound for `R 3 N`. -/
theorem le_R_three_of_subset {N : ℕ} {W : Finset ℤ} (hW : W ⊆ Icc (1 : ℤ) N)
    (hfree : ThreeAPFree (W : Set ℤ)) : W.card ≤ R 3 N :=
  card_le_maxAPFreeCard hW ((isAPOfLengthFree_three_iff _).mpr hfree)

/-- `R 3 N` is the value of `f` on every translate of the interval `{1, …, N}`. -/
theorem R_three_eq_translate (N : ℕ) (c : ℤ) :
    R 3 N = (Icc (1 + c) (N + c)).maxAPFreeCard 3 := by
  have hIcc : (Icc (1 : ℤ) N).image (fun x => x + c) = Icc (1 + c) (N + c) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · intro h
      refine ⟨x - c, ⟨?_, ?_⟩, by omega⟩
      · have h1 : 1 + c ≤ x := h.1
        omega
      · have h2 : x ≤ (N : ℤ) + c := h.2
        omega
  rw [R_three_eq, ← maxAPFreeCard_image_add (Icc (1 : ℤ) N) c, hIcc]

/-- **Subadditivity of `R 3`.** `R 3 (N + M) ≤ R 3 N + R 3 M`: a progression-free subset of
`{1, …, N + M}` meets `{1, …, N}` and its complement, a translate of `{1, …, M}`. -/
theorem R_three_add_le (N M : ℕ) : R 3 (N + M) ≤ R 3 N + R 3 M := by
  classical
  simp only [R_three_eq, maxAPFreeCard_three]
  obtain ⟨W, hW, hcard, hfree⟩ := addRothNumber_spec (Icc (1 : ℤ) ((N + M : ℕ) : ℤ))
  rw [← hcard]
  have hfree1 : ThreeAPFree (((W ∩ Icc (1 : ℤ) N) : Finset ℤ) : Set ℤ) :=
    hfree.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  have hfree2 : ThreeAPFree (((W \ Icc (1 : ℤ) N) : Finset ℤ) : Set ℤ) :=
    hfree.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hsplit : W = (W ∩ Icc (1 : ℤ) N) ∪ (W \ Icc (1 : ℤ) N) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ Icc (1 : ℤ) N <;> simp [h]
  have hdis : Disjoint (W ∩ Icc (1 : ℤ) N) (W \ Icc (1 : ℤ) N) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 (Finset.mem_inter.mp hx).2
  rw [hsplit, Finset.card_union_of_disjoint hdis]
  have h3 := le_R_three_of_subset Finset.inter_subset_right hfree1
  rw [R_three_eq, maxAPFreeCard_three] at h3
  have h4 : (W \ Icc (1 : ℤ) N).card ≤ addRothNumber (Icc (1 : ℤ) M) := by
    have hsub : (W \ Icc (1 : ℤ) N).image (fun x : ℤ => x - (N : ℤ)) ⊆ Icc (1 : ℤ) M := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
      have hxI := Finset.mem_Icc.mp (hW hxW)
      have hxN : ¬ (1 ≤ x ∧ x ≤ (N : ℤ)) := fun hmem => (Finset.mem_sdiff.mp hx).2 (Finset.mem_Icc.mpr hmem)
      simp only [Finset.mem_Icc] at hxN ⊢
      push_cast at hxI ⊢
      omega
    have hfree3 : ThreeAPFree (((W \ Icc (1 : ℤ) N).image (fun x : ℤ => x - (N : ℤ)) :
        Finset ℤ) : Set ℤ) := by
      refine (ThreeAPFree_image_iff (fun _ _ h => ?_) (fun x y z => ?_)).mpr hfree2
      · linarith [h]
      · constructor <;> intro h <;> linarith [h]
    have := le_R_three_of_subset hsub hfree3
    rwa [Finset.card_image_of_injective _ (fun _ _ h => by linarith [h]),
      R_three_eq, maxAPFreeCard_three] at this
  omega

end R

end Erdos201

end
