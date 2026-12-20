module

public import Erdos201.Arcs

/-!
# Fibre counting

`fibre_bound`: every fibre is 3-term-progression-free in its first coordinate, so its size is at
most `A.maxAPFreeCard 3`. `transfer` sums this over all `p` intercepts.
-/

@[expose] public section

namespace Erdos201
open Finset
variable {A E : Finset ℤ} {N p W : ℕ}

lemma fibre_bound {α β : ZMod p}
    (hp : (4*N-2)*W ≤ p) (hE : E ⊆ Icc (1:ℤ) N) (free : ThreeAPFree (E : Set ℤ)) :
    (fibre A E W α β).card ≤ A.maxAPFreeCard 3 := by
  let S := fibre A E W α β
  let f : (ℤ × ℕ) × ℤ → ℤ := fun x => x.1.1
  have inj : Set.InjOn f S := by
    rintro ⟨⟨a,u⟩,e⟩ hx ⟨⟨b,v⟩,d⟩ hy eq
    change a = b at eq
    subst b
    obtain ⟨he,_,hu⟩ := labels hp hE free hx hy hy (by rfl)
    change e = d at he
    change u+v = v+v at hu
    have : u = v := by omega
    rw [this,he]
  change S.card ≤ _
  rw [← card_image_iff.mpr inj]
  apply card_le_maxAPFreeCard
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (data_of hE hx).1
  apply (isAPOfLengthFree_three_iff _).mpr
  intro a ha b hb c hc eq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  change x.1.1 + z.1.1 = y.1.1+y.1.1 at eq
  change x.1.1 = y.1.1
  by_contra hn
  obtain ⟨he,_,hu⟩ := labels hp hE free hx hy hz eq
  obtain ⟨ax,xu,_,_,_,xc⟩ := data_of hE hx
  obtain ⟨ay,yu,_,_,_,yc⟩ := data_of hE hy
  obtain ⟨az,zu,_,_,_,_⟩ := data_of hE hz
  have good := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2
  apply good (y.1.1-x.1.1) (step_mem ax ay hn)
  · exact mem_filter.mpr ⟨ay,by rwa [show y.1.1-(y.1.1-x.1.1)=x.1.1 by omega],
      by rwa [show y.1.1+(y.1.1-x.1.1)=z.1.1 by omega]⟩
  apply mem_image.mpr
  refine ⟨(y.1.2:ℤ)-x.1.2,mem_Icc.mpr ?_,?_⟩
  · unfold radius
    omega
  · rw [show (y.1.2:ℤ)-x.1.2 = code W y.2 y.1.2 - code W x.2 x.1.2 by
          unfold code; rw [he]; ring,Int.cast_sub,yc,xc,Int.cast_sub]
    ring

/-- Count surviving points over all intercepts of a fixed slope. -/
lemma transfer [NeZero p] (α : ZMod p)
    (hp : (4*N-2)*W ≤ p) (hE : E ⊆ Icc (1:ℤ) N) (free : ThreeAPFree (E : Set ℤ)) :
    (allowed A W α).card * E.card ≤ p * A.maxAPFreeCard 3 := by
  have h := sum_le_sum (s:=univ) (fun β _ => fibre_bound (A:=A) (α:=α) (β:=β) hp hE free)
  unfold fibre at h
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by intros; exact mem_univ _),
    card_product,sum_const,card_univ,ZMod.card,smul_eq_mul] at h
  exact h
end Erdos201

end
