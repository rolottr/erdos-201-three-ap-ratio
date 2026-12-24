module

public import Erdos201.Free
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Hosts: the quadratic bound and its first consequences for `G 3`

A *host* is a finite set of integers and its level is `A.maxAPFreeCard 3`, the largest size of a
subset without a 3-term arithmetic progression, written `f(A)`. This module
proves the quadratic bound (the inequality inside the proof of Lemma 3 (4) of the
deficient-hosts notes, `docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` (version 0.1.0)),

`2 * A.card ≤ A.maxAPFreeCard 3 * (A.maxAPFreeCard 3 + 1)` (`two_mul_card_le`),

by the greedy argument: a set `A` has a progression-free subset `S` such that every other element
is `2 * z - y` for two elements `y < z` of `S` (`exists_free_cover`), and the pairs `y < z` of `S`
are at most half of the ordered pairs of `S` (`card_lt_pairs`). The bound says that a set
of `N` points with level `a` needs `N ≤ a (a + 1) / 2`, so `G 3 N` grows: `a (a + 1) < 2 * N`
forces `a < G 3 N`, and `G 3` tends to infinity (`tendsto_G_three_atTop`).
-/

@[expose] public section

namespace Erdos201
open Finset

/-- If the largest element `m` of a set cannot be added to a progression-free set `S` of smaller
elements, then `m` is `2 * z - y` for two elements `y < z` of `S`. -/
theorem max_cover_of_not_free {S : Finset ℤ} (hS : ThreeAPFree (S : Set ℤ)) {m : ℤ}
    (hm : ∀ s ∈ S, s < m) (h : ¬ ThreeAPFree ((insert m S : Finset ℤ) : Set ℤ)) :
    ∃ y ∈ S, ∃ z ∈ S, y < z ∧ m = 2 * z - y := by
  have hm' : ∀ s ∈ (S : Set ℤ), s < m := fun s hs => hm s (Finset.mem_coe.mp hs)
  unfold ThreeAPFree at h
  push Not at h
  simp only [Finset.coe_insert, Set.mem_insert_iff] at h
  obtain ⟨a, ha, b, hb, c, hc, heq, hne⟩ := h
  have ha_le : a ≤ m := by
    rcases ha with rfl | ha
    · exact le_rfl
    · exact le_of_lt (hm' a ha)
  have hb_le : b ≤ m := by
    rcases hb with rfl | hb
    · exact le_rfl
    · exact le_of_lt (hm' b hb)
  have hc_le : c ≤ m := by
    rcases hc with rfl | hc
    · exact le_rfl
    · exact le_of_lt (hm' c hc)
  rcases hb with rfl | hb
  · omega
  · have hbS : b ∈ S := Finset.mem_coe.mp hb
    have hblt : b < m := hm' b hb
    rcases ha with rfl | ha
    · rcases hc with rfl | hc
      · omega
      · exact ⟨c, Finset.mem_coe.mp hc, b, hbS, by omega, by omega⟩
    · have haS : a ∈ S := Finset.mem_coe.mp ha
      rcases hc with rfl | hc
      · exact ⟨a, haS, b, hbS, by omega, by omega⟩
      · exact absurd (hS ha hb hc (by linarith [heq])) hne

/-- **Covering lemma.** Every finite set `A` of integers has a progression-free subset `S` such
that every element of `A` outside `S` is `2 * z - y` for two elements `y < z` of `S`. -/
theorem exists_free_cover (A : Finset ℤ) :
    ∃ S : Finset ℤ, S ⊆ A ∧ ThreeAPFree (S : Set ℤ) ∧
      ∀ x ∈ A, x ∈ S ∨ ∃ y ∈ S, ∃ z ∈ S, y < z ∧ x = 2 * z - y := by
  have main : ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n →
      ∃ S : Finset ℤ, S ⊆ A ∧ ThreeAPFree (S : Set ℤ) ∧
        ∀ x ∈ A, x ∈ S ∨ ∃ y ∈ S, ∃ z ∈ S, y < z ∧ x = 2 * z - y := by
    intro n
    induction n with
    | zero =>
      intro A hA
      have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
      subst hA0
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    | succ n ih =>
      intro A hA
      have hpos : 0 < A.card := by omega
      obtain ⟨m, hmA, hmax0⟩ := A.exists_max_image id (Finset.card_pos.mp hpos)
      have hmax : ∀ a ∈ A, a ≤ m := fun a ha => hmax0 a ha
      have hcard' : (A.erase m).card = n := by
        rw [Finset.card_erase_of_mem hmA]
        omega
      obtain ⟨S, hS, hfree, hcover⟩ := ih (A.erase m) hcard'
      have hSm : ∀ s ∈ S, s < m := by
        intro s hs
        obtain ⟨hsm, hsA⟩ := Finset.mem_erase.mp (hS hs)
        exact lt_of_le_of_ne (hmax s hsA) hsm
      by_cases hf : ThreeAPFree ((insert m S : Finset ℤ) : Set ℤ)
      · refine ⟨insert m S, ?_, hf, ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨hmA, hS.trans (Finset.erase_subset _ _)⟩
        · intro x hx
          by_cases hxm : x = m
          · exact Or.inl (by simp [hxm])
          · rcases hcover x (Finset.mem_erase.mpr ⟨hxm, hx⟩) with h
            | ⟨y, hy, z, hz, hlt, heq⟩
            · exact Or.inl (Finset.mem_insert_of_mem h)
            · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, z, Finset.mem_insert_of_mem hz, hlt, heq⟩
      · obtain ⟨y, hy, z, hz, hlt, heq⟩ := max_cover_of_not_free hfree hSm hf
        refine ⟨S, hS.trans (Finset.erase_subset _ _), hfree, ?_⟩
        intro x hx
        by_cases hxm : x = m
        · exact Or.inr ⟨y, hy, z, hz, hlt, hxm ▸ heq⟩
        · rcases hcover x (Finset.mem_erase.mpr ⟨hxm, hx⟩) with h
          | ⟨y', hy', z', hz', hlt', heq'⟩
          · exact Or.inl h
          · exact Or.inr ⟨y', hy', z', hz', hlt', heq'⟩
  exact main _ A rfl

/-- **The pairs of a set.** The pairs `y < z` of elements of `S` are exactly half of the ordered
pairs of distinct elements: reflecting `(y, z)` to `(z, y)` is a bijection from the pairs `y < z`
onto the pairs `z < y`, and with the diagonal `(s, s)`, `s ∈ S`, the two cover `S ×ˢ S`. -/
theorem card_lt_pairs (S : Finset ℤ) :
    2 * ((S ×ˢ S).filter fun p => p.1 < p.2).card + S.card = S.card * S.card := by
  classical
  have hbij : ((S ×ˢ S).filter fun p => p.1 < p.2).card =
      ((S ×ˢ S).filter fun p => p.2 < p.1).card := by
    refine Finset.card_bij (fun p hp => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      obtain ⟨hqP, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hlt⟩, rfl⟩
  have hdiag : S.card = ((S ×ˢ S).filter fun p => p.1 = p.2).card := by
    refine Finset.card_bij (fun s _ => (s, s)) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs⟩, rfl⟩
    · intro a _ b _ h
      exact (congrArg Prod.fst h : a = b)
    · intro q hq
      obtain ⟨hqP, heq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqP
      exact ⟨q.1, hq1, Prod.ext rfl heq⟩
  have hunion : ((S ×ˢ S).filter fun p => p.1 < p.2) ∪ ((S ×ˢ S).filter fun p => p.2 < p.1) ∪
      ((S ×ˢ S).filter fun p => p.1 = p.2) = S ×ˢ S := by
    ext p
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hp
      rcases hp with (hp | hp) | hp
      · exact hp.1
      · exact hp.1
      · exact hp.1
    · rintro ⟨h1, h2⟩
      by_cases hlt : p.1 < p.2
      · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hlt⟩)
      · by_cases hgt : p.2 < p.1
        · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hgt⟩)
        · exact Or.inr ⟨⟨h1, h2⟩, le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)⟩
  have hd1 : Disjoint ((S ×ˢ S).filter fun p => p.1 < p.2)
      ((S ×ˢ S).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hqp
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hqp).2
    omega
  have hd2 : Disjoint ((S ×ˢ S).filter fun p => p.1 < p.2)
      ((S ×ˢ S).filter fun p => p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p hp hqp
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hqp).2
    omega
  have hd3 : Disjoint ((S ×ˢ S).filter fun p => p.2 < p.1)
      ((S ×ˢ S).filter fun p => p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p hp hqp
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hqp).2
    omega
  have hcard : (((S ×ˢ S).filter fun p => p.1 < p.2).card +
      ((S ×ˢ S).filter fun p => p.2 < p.1).card) +
      ((S ×ˢ S).filter fun p => p.1 = p.2).card = (S ×ˢ S).card := by
    conv_rhs => rw [← hunion]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩),
      Finset.card_union_of_disjoint hd1]
  rw [Finset.card_product, ← hbij, ← hdiag] at hcard
  linarith

/-- **The quadratic bound.** A set of `N` integers with
`A.maxAPFreeCard 3 = a` has `2 * N ≤ a * (a + 1)`. -/
theorem two_mul_card_le (A : Finset ℤ) :
    2 * A.card ≤ A.maxAPFreeCard 3 * (A.maxAPFreeCard 3 + 1) := by
  classical
  obtain ⟨S, hS, hfree, hcover⟩ := exists_free_cover A
  have hsub : A \ S ⊆ ((S ×ˢ S).filter fun p => p.1 < p.2).image (fun p => 2 * p.2 - p.1) := by
    intro x hx
    rcases hcover x ((Finset.mem_sdiff.mp hx).1) with h
    | ⟨y, hy, z, hz, hlt, heq⟩
    · exact absurd h ((Finset.mem_sdiff.mp hx).2)
    · exact Finset.mem_image.mpr ⟨(y, z),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hz⟩, hlt⟩, by simp [heq]⟩
  have h1 : (A \ S).card ≤ ((S ×ˢ S).filter fun p => p.1 < p.2).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := card_lt_pairs S
  have hSf : S.card ≤ A.maxAPFreeCard 3 :=
    card_le_maxAPFreeCard hS ((isAPOfLengthFree_three_iff _).mpr hfree)
  have hcard : (A \ S).card = A.card - S.card := Finset.card_sdiff_of_subset hS
  have hsub' : S.card ≤ A.card := Finset.card_le_card hS
  calc 2 * A.card = 2 * S.card + 2 * (A \ S).card := by omega
    _ ≤ 2 * S.card + 2 * ((S ×ˢ S).filter fun p => p.1 < p.2).card := by omega
    _ = S.card * S.card + S.card := by linarith
    _ = S.card * (S.card + 1) := (Nat.mul_succ _ _).symm
    _ ≤ A.maxAPFreeCard 3 * (A.maxAPFreeCard 3 + 1) := Nat.mul_le_mul hSf (by omega)

/-- A set with at most two elements has no 3-term arithmetic progression. -/
theorem threeAPFree_of_card_le_two {W : Finset ℤ} (h : W.card ≤ 2) : ThreeAPFree (W : Set ℤ) := by
  intro x hx y hy z hz heq
  by_contra hxy
  have hzy : z ≠ y := fun hc => hxy (by linarith [heq, hc])
  have hxz : x ≠ z := fun hc => hxy (by linarith [heq, hc])
  have hsub : ({x, y, z} : Finset ℤ) ⊆ W := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_coe.mp hx
    · exact Finset.mem_coe.mp hy
    · exact Finset.mem_coe.mp hz
  have h3 : ({x, y, z} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm hzy]
    · simp [hxz, hxy]
  have := Finset.card_le_card hsub
  omega

/-- The level of a set with at most two elements is its cardinality. -/
theorem maxAPFreeCard_of_card_le_two {W : Finset ℤ} (h : W.card ≤ 2) :
    W.maxAPFreeCard 3 = W.card := by
  rw [maxAPFreeCard_three]
  exact ThreeAPFree.addRothNumber_eq (threeAPFree_of_card_le_two h)

/-! ### Consequences for `G 3` -/

section G
variable {A : Finset ℤ} {N a : ℕ}

/-- The interval is a host: `G 3 N ≤ R 3 N`. -/
theorem G_three_le_R (N : ℕ) : G 3 N ≤ R 3 N :=
  csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨Icc 1 N, interval_card N, rfl⟩

/-- `G 3 N` is at most the level of every set of `N` integers. -/
theorem G_three_le_maxAPFreeCard (hA : A.card = N) : G 3 N ≤ A.maxAPFreeCard 3 :=
  csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨A, hA, rfl⟩

/-- `G 3 N ≤ N`. -/
theorem G_three_le_card (N : ℕ) : G 3 N ≤ N := by
  exact (G_three_le_R N).trans ((maxAPFreeCard_le_card _).trans (interval_card _).le)

/-- `G 3 0 = 0`. -/
theorem G_three_zero : G 3 0 = 0 :=
  Nat.eq_zero_of_le_zero (csInf_le (s := {m : ℕ | ∃ s : Finset ℤ, s.card = 0 ∧ s.maxAPFreeCard 3 = m})
    ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨∅, Finset.card_empty, maxAPFreeCard_empty⟩)

/-- **A set of `N` integers has level more than `a` as soon as `a (a + 1) < 2 * N`.** This is the
contrapositive of the quadratic bound: no set of `N` integers has level at most `a`. -/
theorem G_three_gt_of_two_mul_lt (h : a * (a + 1) < 2 * N) : a < G 3 N := by
  obtain ⟨B, hB, hBmax⟩ := G_attained 3 N
  rw [← hBmax]
  have h2 := two_mul_card_le B
  rw [hB] at h2
  by_contra hcon
  have hcon' : B.maxAPFreeCard 3 ≤ a := by omega
  have h3 := Nat.mul_le_mul hcon' (show B.maxAPFreeCard 3 + 1 ≤ a + 1 by omega)
  linarith

/-- `G 3` tends to infinity. -/
theorem tendsto_G_three_atTop : Filter.Tendsto (G 3) Filter.atTop Filter.atTop := by
  refine (Filter.tendsto_atTop (f := @Filter.atTop ℕ Nat.instPreorder) (m := G 3)
    (β := ℕ)).mpr fun a => ?_
  filter_upwards [Filter.eventually_ge_atTop (a * (a + 1) + 1)] with n hn
  have hlt : a * (a + 1) < 2 * n := by
    have h1 : 0 < a * (a + 1) + 1 := Nat.succ_pos _
    have : a * (a + 1) + 1 ≤ n := hn
    linarith
  exact le_of_lt (G_three_gt_of_two_mul_lt hlt)

end G

end Erdos201

end
