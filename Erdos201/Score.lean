module

public import Erdos201.Fibre

/-!
# Price of a slope

`hits W α d` counts the positions `u` where `α * d` lies in the ball of radius `radius W u`;
`price A W α d` charges a step by its centres and hits, or by `3 * A.card * W` for one hit near
the middle. `triangle` is the exact sum of the ball diameters and `price_sum` bounds the total
price of one step over all slopes by `clipped A d * W ^ 2`.
-/

@[expose] public section

namespace Erdos201
open Finset
variable {p W : ℕ}

def hits (W : ℕ) (α : ZMod p) (d : ℤ) :=
  (range W).filter fun u => α*d ∈ ball p (radius W u)

def price (A : Finset ℤ) (W : ℕ) (α : ZMod p) (d : ℤ) : ℕ :=
  if 50*(centers A d).card ≤ 3*A.card then
    100*(centers A d).card*(hits W α d).card
  else if α*d ∈ ball p ((W-1)/2) then 3*A.card*W else 0

lemma near [Fact p.Prime] (d : ℤ) (hd : (d : ZMod p) ≠ 0) (r : ℕ) :
    (univ.filter fun α : ZMod p => α*d ∈ ball p r).card ≤ 2*r+1 := by
  apply le_trans _ (ball_card p r)
  apply card_le_card_of_injOn (fun α : ZMod p => α * (d : ZMod p))
  · intro α h; exact (mem_filter.mp h).2
  · intro x _ y _ h; exact mul_right_cancel₀ hd h

lemma triangle (h : ℕ) : 2 * (∑ i ∈ range (2*h), (2*radius (2*h) i+1)) = (2*h)^2 := by
  rw [show 2*h=h+h by omega,sum_range_add]
  have hl : (∑ i ∈ range h, (2*radius (h+h) i+1)) = ∑ i ∈ range h, (2*i+1) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold radius
    omega
  have hr : (∑ i ∈ range h, (2*radius (h+h) (h+i)+1)) = ∑ i ∈ range h, (2*i+1) := by
    rw [← sum_range_reflect (fun i => 2*i+1) h]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold radius
    omega
  rw [hl,hr,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul]
  have gauss : (∑ i ∈ range h, i)*2 + h = h*h := by
    rw [sum_range_id_mul_two]
    cases h <;> simp; ring
  nlinarith

lemma price_sum [Fact p.Prime] (A : Finset ℤ) (h : ℕ) (hh : 0 < h)
    (d : ℤ) (hd : (d : ZMod p) ≠ 0) :
    ∑ α : ZMod p, price A (2*h) α d ≤ clipped A d * (2*h)^2 := by
  by_cases he : 50*(centers A d).card ≤ 3*A.card
  · have hs : 2*(∑ α : ZMod p, (hits (2*h) α d).card) ≤ (2*h)^2 := by
      simp only [hits,card_filter]
      rw [sum_comm,← triangle h]
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro i _
      simpa only [card_filter] using near d hd (radius (2*h) i)
    simp only [price,ite_eq_left he,clipped,min_eq_left he,← mul_sum]
    nlinarith only [Nat.mul_le_mul_left (50*(centers A d).card) hs]
  · have hc := near d hd ((2*h-1)/2)
    have hle : (univ.filter fun α : ZMod p => α*d ∈ ball p ((2*h-1)/2)).card ≤ 2*h := by omega
    simp only [price,ite_eq_right he,clipped,min_eq_right (le_of_not_ge he)]
    rw [← sum_filter,sum_const,smul_eq_mul]
    nlinarith only [Nat.mul_le_mul_right (3*A.card*(2*h)) hle]
end Erdos201

end
