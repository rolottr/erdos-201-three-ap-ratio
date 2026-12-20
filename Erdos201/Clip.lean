module

public import Erdos201.Reflection

/-!
# Clipped step cost

`over A d` is the excess of `50 * (centers A d).card` over `3 * A.card` and `clipped A d` caps
the step count at `3 * A.card`. `clipped_bound` is the global bound: the clipped step counts of
`A` sum to at most `(37791 * A.card ^ 2 - 42400 * A.card) / 1600`, for `5 ≤ A.card`.
-/

@[expose] public section

namespace Erdos201
open Finset
def over (A : Finset ℤ) (d : ℤ) := 50*(centers A d).card - 3*A.card
def clipped (A : Finset ℤ) (d : ℤ) := min (50*(centers A d).card) (3*A.card)

variable {A : Finset ℤ} {b c : ℤ}

lemma step_pay (hc : c ∈ A) (_hb : b ∈ A)
    (best : (fail A b).card ≤ (fail A c).card) :
    200*(mids A (spanOf A) c).card ≤ 153*A.card + over A (2*(c-b)) := by
  have := fail_count hc
  have := reflection A b c
  unfold over
  omega

lemma cost_point (hN : 5 ≤ A.card) (hc : c ∈ A) (hb : b ∈ A)
    (best : (fail A b).card ≤ (fail A c).card) :
    200*(mids A (spanOf A) c).card + loss (153*A.card) (rank A c) +
      loss (153*A.card) (tailRank A c) ≤ 153*A.card + over A (2*(c-b)) := by
  have := step_pay hc hb best
  obtain ⟨hl,hr⟩ := rank_bound hc
  have := rank_total hc
  have h := fail_count hc
  unfold loss
  omega

lemma total_steps (A D : Finset ℤ) :
    ∑ d ∈ D, (centers A d).card = ∑ c ∈ A, (mids A D c).card := by
  simp only [centers,mids,card_filter]
  rw [sum_comm]

lemma charge (A : Finset ℤ) (b : ℤ) :
    (∑ c ∈ A, over A (2*(c-b))) ≤ (∑ d ∈ spanOf A, over A d) + 47*A.card := by
  let f := fun c : ℤ => 2*(c-b)
  have he : (∑ c ∈ A, over A (f c)) = ∑ d ∈ A.image f, over A d :=
    (sum_image (by intro x _ y _ h; dsimp [f] at h; omega)).symm
  let B := (A.image f).filter (fun d => d ∈ spanOf A)
  have hs : B ⊆ spanOf A := fun _ h => (mem_filter.mp h).2
  have hlo : (∑ d ∈ B, over A d) ≤ ∑ d ∈ spanOf A, over A d :=
    sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
  have hu : ∀ d ∈ A.image f, d ∉ spanOf A → d ≠ 0 → over A d = 0 := by
    intro d _ hd hn
    have hc : centers A d = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c h
      obtain ⟨hc,hl,_⟩ := mem_filter.mp h
      have hh := step_mem hl hc (by omega)
      rw [show c-(c-d)=d by omega] at hh
      exact hd hh
    simp [over,hc]
  have hi : (∑ d ∈ A.image f, over A d) ≤ ∑ d ∈ insert 0 B, over A d := by
    rw [← sum_filter_ne_zero]
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
    intro d hh
    obtain ⟨hd,hne⟩ := mem_filter.mp hh
    by_cases hz : d = 0
    · exact mem_insert.mpr (.inl hz)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hd,by
      by_contra hn
      exact hne (hu d hd hn hz)⟩))
  have hz : (0 : ℤ) ∉ B := fun h => (mem_erase.mp (hs h)).1 rfl
  rw [sum_insert hz] at hi
  have ho : over A 0 ≤ 47*A.card := by
    have hs : (centers A 0).card ≤ A.card := card_filter_le _ _
    unfold over
    omega
  change (∑ c ∈ A, over A (f c)) ≤ _
  omega

theorem clipped_bound (A : Finset ℤ) (hN : 5 ≤ A.card) :
    1600 * (∑ d ∈ spanOf A, clipped A d) + 42400 * A.card ≤ 37791 * A.card^2 := by
  obtain ⟨b,hb,hmin⟩ := exists_min_image A (fun x => (fail A x).card) (card_pos.mp (by omega))
  have hs := sum_le_sum (s:=A) fun c hc => cost_point hN hc hb (hmin c hc)
  have hl := rank_sum (A:=A) (rank A) (by
    intro x hx y hy h
    rcases lt_trichotomy x y with hlt | hxy | hgt
    · exact False.elim ((rank_lt hx hlt).ne h)
    · exact hxy
    · exact False.elim ((rank_lt hy hgt).ne h.symm)) (fun c h => by have := rank_total h; omega) (153*A.card)
  have hr := rank_sum (A:=A) (tailRank A) (by
    intro x hx y hy h
    rcases lt_trichotomy x y with hlt | hxy | hgt
    · exact False.elim ((tail_lt hx hy hlt).ne h.symm)
    · exact hxy
    · exact False.elim ((tail_lt hy hx hgt).ne h)) (fun c h => by have := rank_total h; omega) (153*A.card)
  simp only [sum_add_distrib,← mul_sum,hl,hr,sum_const,smul_eq_mul] at hs
  have he : (∑ d ∈ spanOf A, clipped A d) + (∑ d ∈ spanOf A, over A d) =
      50 * ∑ c ∈ A, (mids A (spanOf A) c).card := by
    rw [← total_steps, mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    unfold clipped over
    omega
  have h := charge A b
  have hloss := loss_bound A.card
  have hn : 0 ≤ ∑ d ∈ spanOf A, over A d := Nat.zero_le _
  nlinarith only [hn,hs,he,h,hloss]
end Erdos201

end
