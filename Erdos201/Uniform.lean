module

public import Erdos201.Loss

/-!
# The uniform bounds

`comparison` proves `1242209 * E.card ≤ 5120000 * A.maxAPFreeCard 3` for every set `E ⊆ Icc 1
A.card` that is 3-term-progression-free, when `5 ≤ A.card` (its proof averages over primes), so
it is the theorem for an arbitrary such set `A`. `uniform_thm` specialises it to the set that
attains `G 3 N` and closes the cases `N ≤ 4` by hand, and `elementary_thm` is its rounding to
`31 / 128`. The public theorems `Erdos201.uniform` and `Erdos201.elementary` with the
`Challenge.lean` statements are declared in `Solution.lean`.
-/

@[expose] public section

namespace Erdos201
open Finset

lemma comparison (A E : Finset ℤ) (hN : 5 ≤ A.card)
    (hE : E ⊆ Icc (1:ℤ) A.card) (free : ThreeAPFree (E : Set ℤ)) :
    1242209 * E.card ≤ 5120000 * A.maxAPFreeCard 3 := by
  let n := A.card
  have hn : 5 ≤ n := hN
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (16*n*n + (spanOf A).sup Int.natAbs + 1)
  have : Fact p.Prime := ⟨prime⟩
  have nz : ∀ d ∈ spanOf A, (d : ZMod p) ≠ 0 := by
    intro d hd eq
    apply (mem_erase.mp hd).1
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp eq)
    have := le_sup (f:=Int.natAbs) hd
    omega
  let h := p/(8*n)+1
  have hd : 0 < 8*n := by omega
  have hh : 2*n < h := by
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
  have hlo : (4*n-2)*(2*h) ≤ p := by
    have hm : 8*n*h ≤ p + 8*n := by
      unfold h
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le p (8*n)) _
    nlinarith only [hm,hh,congrArg (fun x : ℕ => x*(2*h)) (show 4*n-2+2=4*n by omega)]
  have hhi : p ≤ 4*n*(2*h) := by
    unfold h
    nlinarith [Nat.div_add_mod p (8*n),Nat.mod_lt p hd]
  obtain ⟨α,hs⟩ := choose_slope hN (by omega : 0 < h) hlo nz
  have ht := transfer (A:=A) α hlo hE free
  have hl := survivors (by omega : 0 < 2*h) hs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n*(2*h) by exact Nat.mul_pos (by omega) (by omega))
  change 1242209*n*(2*h) ≤ _ at hl
  nlinarith only [Nat.mul_le_mul_right E.card hl,ht,Nat.mul_le_mul_right (A.maxAPFreeCard 3) hhi]

theorem uniform_thm (N : ℕ) : 1242209 * R 3 N ≤ 5120000 * G 3 N := by
  classical
  obtain ⟨A,rfl,ha⟩ := G_attained 3 N
  rw [← ha]
  let I := Icc (1:ℤ) A.card
  have hne : (I.powerset.filter fun t : Finset ℤ => (t : Set ℤ).IsAPOfLengthFree 3).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    apply (isAPOfLengthFree_three_iff _).mpr
    intro a h
    simp at h
  obtain ⟨E,he,hcard⟩ := sup_mem_of_nonempty (f:=Finset.card) hne
  change E.card = R 3 A.card at hcard
  rw [← hcard]
  obtain ⟨hi,hf⟩ := mem_filter.mp he
  have sub := mem_powerset.mp hi
  by_cases hn : 5 ≤ A.card
  · exact comparison A E hn sub ((isAPOfLengthFree_three_iff _).mp hf)
  have bound : E.card ≤ A.card := (card_le_card sub).trans (interval_card A.card).le
  by_cases hz : 0 < A.card
  · obtain ⟨a,ha⟩ := card_pos.mp hz
    have low : 1 ≤ A.maxAPFreeCard 3 := by
      rw [← card_singleton a]
      apply card_le_maxAPFreeCard (singleton_subset_iff.mpr ha)
      apply (isAPOfLengthFree_three_iff _).mpr
      intro x hx y hy z hz _
      simp at hx hy
      exact hx.trans hy.symm
    omega
  omega

theorem elementary_thm (N : ℕ) : 31 * R 3 N ≤ 128 * G 3 N := by
  have := uniform_thm N
  omega
end Erdos201

end
