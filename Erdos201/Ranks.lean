module

public import Erdos201.Pinned
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rank and tail rank

For a finite set `A` of integers and one of its elements `c`, `rank A c` and `tailRank A c` count
the elements below and above `c`. `loss K i = K - 400 * i` is the cost charged to the `i`-th
smallest rank; `rank_sum` turns the sum over `A` into a sum over `range A.card` and `loss_bound`
is the quadratic lower bound for that sum.
-/

@[expose] public section

namespace Erdos201
open Finset
def rank (A : Finset ℤ) (c : ℤ) := (A.filter (· < c)).card
def tailRank (A : Finset ℤ) (c : ℤ) := (A.filter (c < ·)).card
variable {A : Finset ℤ} {b c : ℤ}

lemma rank_total (hc : c ∈ A) : rank A c + tailRank A c + 1 = A.card := by
  let L := A.filter (· < c)
  let U := A.filter (c < ·)
  have he : A = insert c (L ∪ U) := by
    ext x
    simp only [L,U,mem_insert,mem_union,mem_filter]
    grind
  have hd : Disjoint L U := by
    rw [disjoint_left]
    intro x h g
    exact (mem_filter.mp h).2.asymm (mem_filter.mp g).2
  have hn : c ∉ L ∪ U := by simp [L,U]
  exact ((congrArg Finset.card he).trans ((card_insert_of_notMem hn).trans
    (congrArg (· + 1) (card_union_of_disjoint hd)))).symm

lemma rank_lt (hb : b ∈ A) (h : b < c) : rank A b < rank A c := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨ha,hb'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,hb'.trans h⟩
  intro sub
  exact lt_irrefl b (mem_filter.mp (sub (mem_filter.mpr ⟨hb,h⟩))).2

lemma tail_lt (hb : b ∈ A) (hc : c ∈ A) (h : b < c) : tailRank A c < tailRank A b := by
  have := rank_lt hb h
  have := rank_total hb
  have := rank_total hc
  omega

def loss (K i : ℕ) := K - 400*i

lemma rank_sum (f : ℤ → ℕ) (hin : Set.InjOn f A) (lt : ∀ c ∈ A, f c < A.card)
    (K : ℕ) : ∑ c ∈ A, loss K (f c) = ∑ i ∈ range A.card, loss K i := by
  have he : A.image f = range A.card := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (lt x hx)
    · rw [card_range,card_image_iff.mpr hin]
  rw [← he, sum_image hin]

lemma loss_bound (N : ℕ) :
    (153*N)^2 + 400*(153*N) ≤ 800 * ∑ i ∈ range N, loss (153*N) i := by
  let K := 153*N
  let k := (K+399)/400
  have hk : k ≤ N := by unfold k K; omega
  have lower : (∑ i ∈ range k, K) ≤ ∑ i ∈ range k, (loss K i + 400*i) := by
    apply sum_le_sum
    intro i hi
    unfold loss
    omega
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum] at lower
  have sl : (∑ i ∈ range k, loss K i) ≤ ∑ i ∈ range N, loss K i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) (by intros; omega)
  have gauss : (∑ i ∈ range k, i)*2 + k = k*k := by
    rw [sum_range_id_mul_two]
    cases k <;> simp; ring
  have hx : K ≤ 400*k := by unfold k; omega
  have hy : 400*k ≤ K+400 := by unfold k; omega
  change K^2 + 400*K ≤ 800 * ∑ i ∈ range N, loss K i
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hx
  have hd' : d ≤ 400 := by omega
  nlinarith [Nat.mul_le_mul_left d hd',congrArg (· * K) hd,congrArg (· * k) hd,congrArg (· * d) hd]
end Erdos201

end
