module

public import Erdos201.Level

/-!
# Unions of hosts: far direct sums and coupled unions

`B + t` is written `B.image (fun b => b + t)`. The *deficient-hosts notes* are
`docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` (version 0.1.0).

* **Far direct sums (Lemma 12 of the deficient-hosts notes).** `FarShift A B t` says that, for numbers bounding `A`
  and `B`, the shift `t` carries `B` beyond `2 a₁ - a₀` and beyond `a₁ + (b₁ - b₀)`. Then no
  3-term progression inside `A ∪ (B + t)` meets both parts (`FarShift.ap`), so the progression-free
  subsets of the union are exactly the unions of one of each part, and
  `f(A ∪ (B + t)) = f(A) + f(B)` (`maxAPFreeCard_farShift`).
* **The defect and the lag of a direct sum** (Lemma 12 and the convention `D ≥ 0` of the
  deficient-hosts notes). `defect N M = R 3 N + R 3 M - R 3 (N + M)`
  is at least `0`; for a far direct sum `lag(A ∪ (B + t)) = lag A + lag B - defect |A| |B|`
  (`lag_farShift`), so the lag is at most the sum of the lags (`lag_farShift_le`), and the direct
  sum has positive lag exactly when the defect is smaller than the sum of the lags
  (`lag_farShift_pos_iff`), and is a deficient size then (`deficient_of_farShift`).
* **The lag of a coupled union (Lemma 14 (2) of the deficient-hosts notes).** For *every* `A`, `B`, `t`,
  `lag(A ∪ (B + t)) = lag A + lag B - defect |A| |B| + c - i`, where `c` is the cross-loss
  `f(A) + f(B) - f(A ∪ (B + t)) ≥ 0` and `i` the overlap loss, the drop of `R 3` caused by the
  overlap of the parts,
  `R 3 (|A| + |B|) - R 3 |A ∪ (B + t)| ≥ 0` (`lag_union`, `crossLoss_nonneg`, `overlapLoss_nonneg`).
-/

@[expose] public section

namespace Erdos201
open Finset

variable {A B : Finset ℤ} {t : ℤ}

/-! ### Far direct sums -/

/-- `FarShift A B t`: with numbers `a₀ ≤ a₁` bounding `A` and `b₀ ≤ b₁` bounding `B`, the shift
`t` carries `B` so far beyond `A` that no 3-term progression inside `A ∪ (B + t)` meets both
parts: `t + b₀` exceeds `2a₁ - a₀` and `a₁ + (b₁ - b₀)`. -/
def FarShift (A B : Finset ℤ) (t : ℤ) : Prop :=
  ∃ a₀ a₁ b₀ b₁ : ℤ, (∀ a ∈ A, a₀ ≤ a ∧ a ≤ a₁) ∧ (∀ b ∈ B, b₀ ≤ b ∧ b ≤ b₁) ∧
    2 * a₁ - a₀ < t + b₀ ∧ a₁ + (b₁ - b₀) < t + b₀

/-- A far shift stays far for subsets. -/
theorem FarShift.mono (h : FarShift A B t) {A' B' : Finset ℤ} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    FarShift A' B' t := by
  obtain ⟨a₀, a₁, b₀, b₁, hA0, hB0, h1, h2⟩ := h
  exact ⟨a₀, a₁, b₀, b₁, fun a ha => hA0 a (hA ha), fun b hb => hB0 b (hB hb), h1, h2⟩

/-- Every element of `A` is below every element of `B + t`. -/
theorem FarShift.lt (h : FarShift A B t) : ∀ a ∈ A, ∀ b ∈ B, a < b + t := by
  obtain ⟨a₀, a₁, b₀, b₁, hA, hB, h1, h2⟩ := h
  intro a ha b hb
  obtain ⟨ha0, ha1⟩ := hA a ha
  obtain ⟨hb0, hb1⟩ := hB b hb
  omega

/-- Inside a far direct sum, a 3-term progression lies entirely in one part. -/
theorem FarShift.ap (h : FarShift A B t) {x y z : ℤ}
    (hx : x ∈ A ∪ B.image (fun b => b + t)) (hy : y ∈ A ∪ B.image (fun b => b + t))
    (hz : z ∈ A ∪ B.image (fun b => b + t)) (heq : x + z = 2 * y) :
    (x ∈ A ∧ y ∈ A ∧ z ∈ A) ∨
      (x ∈ B.image (fun b => b + t) ∧ y ∈ B.image (fun b => b + t) ∧
        z ∈ B.image (fun b => b + t)) := by
  obtain ⟨a₀, a₁, b₀, b₁, hA, hB, h1, h2⟩ := h
  have HA : ∀ c ∈ A, a₀ ≤ c ∧ c ≤ a₁ := hA
  have HB : ∀ c ∈ B.image (fun b => b + t), t + b₀ ≤ c ∧ c ≤ t + b₁ := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hb0, hb1⟩ := hB b hb
    omega
  simp only [Finset.mem_union] at hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact Or.inl ⟨hx, hy, hz⟩
  · exfalso
    obtain ⟨hx0, hx1⟩ := HA x hx
    obtain ⟨hy0, hy1⟩ := HA y hy
    obtain ⟨hz0, hz1⟩ := HB z hz
    omega
  · exfalso
    obtain ⟨hx0, hx1⟩ := HA x hx
    obtain ⟨hy0, hy1⟩ := HB y hy
    obtain ⟨hz0, hz1⟩ := HA z hz
    omega
  · exfalso
    obtain ⟨hx0, hx1⟩ := HA x hx
    obtain ⟨hy0, hy1⟩ := HB y hy
    obtain ⟨hz0, hz1⟩ := HB z hz
    omega
  · exfalso
    obtain ⟨hx0, hx1⟩ := HB x hx
    obtain ⟨hy0, hy1⟩ := HA y hy
    obtain ⟨hz0, hz1⟩ := HA z hz
    omega
  · exfalso
    obtain ⟨hx0, hx1⟩ := HB x hx
    obtain ⟨hy0, hy1⟩ := HA y hy
    obtain ⟨hz0, hz1⟩ := HB z hz
    omega
  · exfalso
    obtain ⟨hx0, hx1⟩ := HB x hx
    obtain ⟨hy0, hy1⟩ := HB y hy
    obtain ⟨hz0, hz1⟩ := HA z hz
    omega
  · exact Or.inr ⟨hx, hy, hz⟩

/-- The parts of a far direct sum are disjoint. -/
theorem FarShift.disjoint (h : FarShift A B t) : Disjoint A (B.image (fun b => b + t)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨b, hbe, hab⟩ := Finset.mem_image.mp hb
  exact lt_irrefl _ ((h.lt a ha b hbe).trans_eq hab)

theorem FarShift.card (h : FarShift A B t) :
    (A ∪ B.image (fun b => b + t)).card = A.card + B.card := by
  rw [Finset.card_union_of_disjoint h.disjoint,
    Finset.card_image_of_injective _ (fun _ _ h' => by linarith [h'])]

/-- A subset of a far direct sum is progression-free exactly when its two parts are. -/
theorem FarShift.free_iff (h : FarShift A B t) {W : Finset ℤ}
    (hW : W ⊆ A ∪ B.image (fun b => b + t)) :
    ThreeAPFree ((W : Set ℤ)) ↔ ThreeAPFree ((W ∩ A : Finset ℤ) : Set ℤ) ∧
      ThreeAPFree ((W ∩ B.image (fun b => b + t) : Finset ℤ) : Set ℤ) := by
  constructor
  · intro hfree
    exact ⟨hfree.mono (Finset.coe_subset.mpr inter_subset_left),
      hfree.mono (Finset.coe_subset.mpr inter_subset_left)⟩
  · rintro ⟨h1, h2⟩ x hx y hy z hz heq
    have hxW : x ∈ W := Finset.mem_coe.mp hx
    have hyW : y ∈ W := Finset.mem_coe.mp hy
    have hzW : z ∈ W := Finset.mem_coe.mp hz
    have hx' : x ∈ A ∪ B.image (fun b => b + t) := hW hxW
    have hy' : y ∈ A ∪ B.image (fun b => b + t) := hW hyW
    have hz' : z ∈ A ∪ B.image (fun b => b + t) := hW hzW
    rcases h.ap hx' hy' hz' (by linarith [heq]) with ⟨hxA, hyA, hzA⟩ | ⟨hxB, hyB, hzB⟩
    · exact h1 (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hxW, hxA⟩))
        (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hyW, hyA⟩))
        (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hzW, hzA⟩)) heq
    · exact h2 (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hxW, hxB⟩))
        (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hyW, hyB⟩))
        (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hzW, hzB⟩)) heq

/-- **Far direct sums are additive** (Lemma 12 of the deficient-hosts notes). -/
theorem maxAPFreeCard_farShift (h : FarShift A B t) :
    (A ∪ B.image (fun b => b + t)).maxAPFreeCard 3 = A.maxAPFreeCard 3 + B.maxAPFreeCard 3 := by
  classical
  have hB : (B.image (fun b => b + t)).maxAPFreeCard 3 = B.maxAPFreeCard 3 :=
    maxAPFreeCard_image_add B t
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW, hcW, hfW⟩ := maxAPFreeCard_attained _
    obtain ⟨hf1, hf2⟩ := (h.free_iff hW).mp hfW
    have hdis : Disjoint (W ∩ A) (W ∩ B.image (fun b => b + t)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact Finset.disjoint_left.mp h.disjoint (Finset.mem_inter.mp ha1).2
        (Finset.mem_inter.mp ha2).2
    have hcard : (W ∩ A).card + (W ∩ B.image (fun b => b + t)).card = W.card := by
      rw [← Finset.card_union_of_disjoint hdis, ← Finset.inter_union_distrib_left,
        Finset.inter_eq_left.mpr hW]
    rw [← hcW, ← hcard]
    refine Nat.add_le_add
      (card_le_maxAPFreeCard inter_subset_right ((isAPOfLengthFree_three_iff _).mpr hf1)) ?_
    exact (card_le_maxAPFreeCard inter_subset_right ((isAPOfLengthFree_three_iff _).mpr hf2)).trans
      (le_of_eq hB)
  · obtain ⟨W₁, hW₁, hc₁, hf₁⟩ := maxAPFreeCard_attained A
    obtain ⟨W₂, hW₂, hc₂, hf₂⟩ := maxAPFreeCard_attained B
    have hsub : W₁ ∪ W₂.image (fun b => b + t) ⊆ A ∪ B.image (fun b => b + t) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (hW₁ h)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hW₂ hb))
    have hfree : ThreeAPFree (((W₁ ∪ W₂.image (fun b => b + t)) : Finset ℤ) : Set ℤ) := by
      refine (h.free_iff hsub).mpr ⟨?_, ?_⟩
      · refine hf₁.mono ?_
        intro a ha
        have ha' : a ∈ (W₁ ∪ W₂.image (fun b => b + t)) ∩ A := Finset.mem_coe.mp ha
        rcases Finset.mem_union.mp (Finset.mem_inter.mp ha').1 with h' | h'
        · exact Finset.mem_coe.mpr h'
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h'
          exact (Finset.disjoint_left.mp h.disjoint (Finset.mem_inter.mp ha').2
            (Finset.mem_image_of_mem _ (hW₂ hb))).elim
      · have hfree2 : ThreeAPFree ((W₂.image (fun b => b + t) : Finset ℤ) : Set ℤ) :=
          (ThreeAPFree_image_iff (fun _ _ h => by linarith [h]) (fun x y z => by
            constructor <;> intro h <;> linarith [h])).mpr hf₂
        refine hfree2.mono ?_
        intro a ha
        have ha' : a ∈ (W₁ ∪ W₂.image (fun b => b + t)) ∩ B.image (fun b => b + t) :=
          Finset.mem_coe.mp ha
        rcases Finset.mem_union.mp (Finset.mem_inter.mp ha').1 with h' | h'
        · exact (Finset.disjoint_left.mp h.disjoint (hW₁ h')
            (Finset.mem_inter.mp ha').2).elim
        · exact Finset.mem_coe.mpr h'
    have hdis2 : Disjoint W₁ (W₂.image (fun b => b + t)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact Finset.disjoint_left.mp h.disjoint (hW₁ ha1) (Finset.image_subset_image hW₂ ha2)
    have hcard := card_le_maxAPFreeCard hsub ((isAPOfLengthFree_three_iff _).mpr hfree)
    rw [Finset.card_union_of_disjoint hdis2, Finset.card_image_of_injective _ (fun _ _ h' => by
      linarith [h']), hc₁, hc₂] at hcard
    exact hcard

/-! ### The defect and the lag of a direct sum -/

/-- The defect of `R 3` at `(N, M)`: how far `R 3 (N + M)` is below `R 3 N + R 3 M`. -/
noncomputable def defect (N M : ℕ) : ℤ := (R 3 N : ℤ) + (R 3 M : ℤ) - (R 3 (N + M) : ℤ)

theorem defect_nonneg_thm (N M : ℕ) : 0 ≤ defect N M := by
  have := R_three_add_le N M
  simp [defect]
  omega

/-- **The lag of a far direct sum** (Lemma 12 of the deficient-hosts notes). -/
theorem lag_farShift (h : FarShift A B t) :
    lag (A ∪ B.image (fun b => b + t)) = lag A + lag B - defect A.card B.card := by
  rw [lag, lag, lag, defect, h.card, maxAPFreeCard_farShift h]
  push_cast
  ring

/-- **The lag of a far direct sum is at most the sum of the lags, with
equality exactly when the defect vanishes.** -/
theorem lag_farShift_le (h : FarShift A B t) :
    lag (A ∪ B.image (fun b => b + t)) ≤ lag A + lag B ∧
      (lag (A ∪ B.image (fun b => b + t)) = lag A + lag B ↔ defect A.card B.card = 0) := by
  rw [lag_farShift h]
  have := defect_nonneg_thm A.card B.card
  omega

/-- **A far direct sum has positive lag exactly when the defect is smaller
than the sum of the lags.** -/
theorem lag_farShift_pos_iff (h : FarShift A B t) :
    0 < lag (A ∪ B.image (fun b => b + t)) ↔ defect A.card B.card < lag A + lag B := by
  rw [lag_farShift h]
  omega

/-- A far direct sum with positive lag is a deficient size. -/
theorem deficient_of_farShift (h : FarShift A B t)
    (hpos : defect A.card B.card < lag A + lag B) :
    Deficient (A ∪ B.image (fun b => b + t)).card :=
  deficient_of_pos_lag ((lag_farShift_pos_iff h).mpr hpos)

/-! ### Coupled unions -/

/-- The cross-loss of a union: how far the level of `A ∪ (B + t)` is below the sum of the levels. -/
noncomputable def crossLoss (A B : Finset ℤ) (t : ℤ) : ℤ :=
  ((A.maxAPFreeCard 3 + B.maxAPFreeCard 3 : ℕ) : ℤ) -
    ((A ∪ B.image (fun b => b + t)).maxAPFreeCard 3 : ℤ)

/-- The overlap loss: the drop of `R 3` caused by the overlap of the two parts,
`R 3 (|A| + |B|) - R 3 |A ∪ (B + t)|`, zero when the parts are disjoint. -/
noncomputable def overlapLoss (A B : Finset ℤ) (t : ℤ) : ℤ :=
  ((R 3 (A.card + B.card) : ℕ) : ℤ) - ((R 3 ((A ∪ B.image (fun b => b + t)).card) : ℕ) : ℤ)

theorem crossLoss_nonneg (A B : Finset ℤ) (t : ℤ) : 0 ≤ crossLoss A B t := by
  have h := addRothNumber_union_le (A : Finset ℤ) (B.image (fun b => b + t))
  rw [← maxAPFreeCard_three, ← maxAPFreeCard_three, ← maxAPFreeCard_three,
    maxAPFreeCard_image_add] at h
  simp only [crossLoss]
  omega

theorem overlapLoss_nonneg (A B : Finset ℤ) (t : ℤ) : 0 ≤ overlapLoss A B t := by
  have hcard : (A ∪ B.image (fun b => b + t)).card ≤ A.card + B.card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.card_image_of_injective _ (fun _ _ h' => by linarith [h'])]
  have h2 : R 3 ((A ∪ B.image (fun b => b + t)).card) ≤ R 3 (A.card + B.card) :=
    R_three_mono hcard
  simp only [overlapLoss]
  omega

/-- **The lag of a coupled union** (Lemma 14 (2) of the deficient-hosts notes).
For every `A`, `B`, `t`,
`lag (A ∪ (B + t)) = lag A + lag B - defect |A| |B| + crossLoss - overlapLoss`. -/
theorem lag_union (A B : Finset ℤ) (t : ℤ) :
    lag (A ∪ B.image (fun b => b + t)) =
      lag A + lag B - defect A.card B.card + crossLoss A B t - overlapLoss A B t := by
  simp only [lag, defect, crossLoss, overlapLoss]
  push_cast
  ring

/-- For a far direct sum the cross-loss vanishes. -/
theorem crossLoss_farShift (h : FarShift A B t) : crossLoss A B t = 0 := by
  simp [crossLoss, maxAPFreeCard_farShift h]

/-- For a far direct sum the overlap loss vanishes. -/
theorem overlapLoss_farShift (h : FarShift A B t) : overlapLoss A B t = 0 := by
  simp [overlapLoss, h.card]

end Erdos201

end
