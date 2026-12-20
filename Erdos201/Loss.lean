module

public import Erdos201.Average

/-!
# Survivors

`survivors`: for a slope with small enough total price, at least `1242209 * A.card * W / 1280000`
of the `A.card * W` points are allowed.
-/

@[expose] public section

namespace Erdos201
open Finset
variable {p W : ℕ} {A : Finset ℤ}

lemma survivors {α : ZMod p} (hw : 0 < W)
    (hs : 6400*(∑ d ∈ spanOf A, price A W α d) ≤ 37791*A.card*W) :
    1242209*A.card*W ≤ 1280000*(allowed A W α).card := by
  let B := (A ×ˢ range W) \ allowed A W α
  let T := fun d => centers A d ×ˢ hits W α d
  have two (x : ℤ × ℕ) (hx : x ∈ B) :
      2 ≤ ((spanOf A).filter fun d => x ∈ T d).card := by
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hx
    simp only [allowed,mem_filter,hb,true_and,not_forall,not_not] at hn
    obtain ⟨d,hd,hc,he⟩ := hn
    obtain ⟨hm,ne⟩ := opposite hd
    have hu := (mem_product.mp hb).2
    have sub : ({d,-d} : Finset ℤ) ⊆ ((spanOf A).filter fun d => x ∈ T d) := by
      apply insert_subset
      · exact mem_filter.mpr ⟨hd,mem_product.mpr ⟨hc,mem_filter.mpr ⟨hu,he⟩⟩⟩
      apply singleton_subset_iff.mpr
      refine mem_filter.mpr ⟨hm,mem_product.mpr ⟨by rwa [opp_centers],mem_filter.mpr ⟨hu,?_⟩⟩⟩
      simpa using ball_neg he
    simpa [ne] using card_le_card sub
  have cnt : 2*B.card ≤ ∑ d ∈ spanOf A, (T d).card := by
    have h := sum_le_sum two
    rw [sum_const,smul_eq_mul,mul_comm] at h
    refine h.trans ?_
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro d _
    rw [← card_filter]
    exact card_le_card (fun _ hx => (mem_filter.mp hx).2)
  have pay := sum_le_sum (paid hw hs)
  rw [← mul_sum] at pay
  have size := card_sdiff_add_card_eq_card (show allowed A W α ⊆ A ×ˢ range W from filter_subset _ _)
  rw [card_product,card_range] at size
  change B.card + _ = _ at size
  change 100*(∑ d ∈ spanOf A, (T d).card) ≤ _ at pay
  nlinarith only [pay,size,cnt,hs]
end Erdos201

end
