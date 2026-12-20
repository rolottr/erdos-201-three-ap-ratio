module

public import Erdos201.Score

/-!
# Averaging over the slopes

`choose_slope` picks a slope whose total price is at most the average `37791 * A.card * W / 6400`.
`paid` shows that a step with many centres pays its full price, using that the opposite step
`-d` pays the same.
-/

@[expose] public section

namespace Erdos201
open Finset
variable {p W : ℕ} {A : Finset ℤ}

lemma choose_slope [Fact p.Prime] (hN : 5 ≤ A.card) {h : ℕ} (hh : 0 < h)
    (lo : (4*A.card-2)*(2*h) ≤ p)
    (nz : ∀ d ∈ spanOf A, (d : ZMod p) ≠ 0) :
    ∃ α : ZMod p, 6400*(∑ d ∈ spanOf A, price A (2*h) α d) ≤ 37791*A.card*(2*h) := by
  let f := fun α : ZMod p => ∑ d ∈ spanOf A, price A (2*h) α d
  obtain ⟨α,_,hm⟩ := exists_min_image univ f univ_nonempty
  have ha := sum_le_sum hm
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at ha
  have hb : p*f α ≤ (∑ d ∈ spanOf A, clipped A d)*(2*h)^2 := by
    refine ha.trans ?_
    unfold f
    rw [sum_comm,sum_mul]
    exact sum_le_sum fun d hd => price_sum A h hh d (nz d hd)
  refine ⟨α,Nat.le_of_mul_le_mul_left ?_ (Fact.out : Nat.Prime p).pos⟩
  change p * (6400*f α) ≤ _
  have hc := Nat.mul_le_mul_right ((2*h)^2) (clipped_bound A hN)
  have he := congrArg (fun x : ℕ => x*(37791*A.card*(2*h)^2))
    (show 4*A.card-2+2=4*A.card by omega)
  nlinarith only [hb,hc,he,Nat.mul_le_mul_right (37791*A.card*(2*h)) lo,
    Nat.zero_le (A.card*(2*h)^2)]

lemma opposite {d : ℤ} (hd : d ∈ spanOf A) : -d ∈ spanOf A ∧ d ≠ -d := by
  obtain ⟨hn,hs⟩ := mem_erase.mp hd
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hs
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  change b-a ≠ 0 at hn
  change -(b-a) ∈ spanOf A ∧ b-a ≠ -(b-a)
  rw [neg_sub]
  exact ⟨step_mem hb ha (by omega),by omega⟩

lemma opp_centers (A : Finset ℤ) (d : ℤ) : centers A (-d) = centers A d := by
  ext c
  simp [centers,sub_neg_eq_add,← sub_eq_add_neg,and_comm]

lemma paid {α : ZMod p} (hw : 0 < W)
    (hs : 6400*(∑ d ∈ spanOf A, price A W α d) ≤ 37791*A.card*W)
    (d : ℤ) (hd : d ∈ spanOf A) :
    100*(centers A d ×ˢ hits W α d).card ≤ price A W α d := by
  rw [card_product]
  by_cases small : 50*(centers A d).card ≤ 3*A.card
  · simp [price,small,mul_assoc]
  by_cases empty : hits W α d = ∅
  · simp [empty]
  obtain ⟨u,hu⟩ := ne_empty_iff_nonempty.mp empty
  have e : α*d ∈ ball p ((W-1)/2) :=
    ball_mono (by unfold radius; omega) (mem_filter.mp hu).2
  have e' : α*(-d : ℤ) ∈ ball p ((W-1)/2) := by
    simpa using ball_neg e
  obtain ⟨hm,ne⟩ := opposite hd
  have sub : ({d,-d} : Finset ℤ) ⊆ spanOf A := insert_subset hd (singleton_subset_iff.mpr hm)
  have hl := sum_le_sum_of_subset_of_nonneg (f:=price A W α) sub (by intros; omega)
  have pd : price A W α d = 3*A.card*W := by simp only [price,ite_eq_right small,ite_eq_left e]
  have pm : price A W α (-d) = 3*A.card*W := by simp only [price,opp_centers,ite_eq_right small,ite_eq_left e']
  simp only [sum_insert (by simpa using ne : d ∉ ({-d} : Finset ℤ)),sum_singleton,
    pd,pm] at hl
  have ha : 0 < A.card := card_pos.mpr (by
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (centers A d).card by omega)
    exact ⟨c,(mem_filter.mp hc).1⟩)
  have := Nat.mul_pos ha hw
  exfalso
  nlinarith only [hl,hs,this]
end Erdos201

end
