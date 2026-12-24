module

public import Erdos201.Hosts
public import Erdos201.SmallHosts
public import Mathlib.Order.Lattice.Nat

/-!
# Levels: the largest host of a level, lag, deficiency, and the doubling law

The *level* of a host `A` (a finite set of integers) is `A.maxAPFreeCard 3`. For a level `a`,
`M a` is the largest number of points of a host of level at most `a`. The criteria through `M`
read (Lemma 3 of the deficient-hosts notes, `docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` (version 0.1.0)):

* (1) `G 3 N ≤ a` exactly when `M a ≥ N` (`G_three_le_iff_thm`);
* (2) for `j ≤ R 3 N`, the lag `R 3 N - G 3 N` of the size `N` is at least `j` exactly when
  `M (R 3 N - j) ≥ N` (`lag_of_size_ge_iff_thm`);
* (3) `L(s_k) ≥ j` iff `X(k - j) ≥ s_k - s_{k - j + 1} + 1` is not formalized here;
* (4) `M a ≤ a (a + 1) / 2` (`M_le_thm`), from the quadratic bound of `Erdos201/Hosts.lean`.

A host `A` has *lag* `lag A = R 3 A.card - A.maxAPFreeCard 3` (an integer: it is nonnegative
exactly for the hosts that do not beat the interval), a size `N` is *deficient* when
`G 3 N < R 3 N`, and the two notions match (`deficient_iff`). The module ends with the refutation
of the "naive doubling law" (Proposition 15 of the deficient-hosts notes).
-/

@[expose] public section

namespace Erdos201
open Finset

/-! ### The largest number of points of a given level -/

/-- `M a` is the largest number of points of a set of integers whose largest progression-free
subset has at most `a` elements. -/
noncomputable def M (a : ℕ) : ℕ := sSup {n : ℕ | ∃ A : Finset ℤ, A.card = n ∧ A.maxAPFreeCard 3 ≤ a}

theorem two_mul_card_le_of_level_le {A : Finset ℤ} {a : ℕ} (hA : A.maxAPFreeCard 3 ≤ a) :
    2 * A.card ≤ a * (a + 1) := by
  have h1 := two_mul_card_le A
  have h2 : A.maxAPFreeCard 3 * (A.maxAPFreeCard 3 + 1) ≤ a * (a + 1) :=
    Nat.mul_le_mul hA (by omega)
  linarith

/-- The set whose supremum is `M a` is bounded: the quadratic bound. -/
theorem M_bddAbove (a : ℕ) :
    BddAbove {n : ℕ | ∃ A : Finset ℤ, A.card = n ∧ A.maxAPFreeCard 3 ≤ a} :=
  ⟨a * (a + 1) / 2, fun n hn => by
    have hn' : ∃ A : Finset ℤ, A.card = n ∧ A.maxAPFreeCard 3 ≤ a := hn
    obtain ⟨A, rfl, hA⟩ := hn'
    have h := two_mul_card_le_of_level_le hA
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)⟩

theorem M_set_nonempty (a : ℕ) :
    {n : ℕ | ∃ A : Finset ℤ, A.card = n ∧ A.maxAPFreeCard 3 ≤ a}.Nonempty :=
  ⟨0, ⟨∅, Finset.card_empty, maxAPFreeCard_empty.le.trans (Nat.zero_le a)⟩⟩

theorem le_M {A : Finset ℤ} {a : ℕ} (hA : A.maxAPFreeCard 3 ≤ a) : A.card ≤ M a :=
  le_csSup (M_bddAbove a) ⟨A, rfl, hA⟩

/-- **The quadratic bound in terms of `M`** (Lemma 3 (4) of the deficient-hosts notes).
`M a ≤ a (a + 1) / 2`. -/
theorem M_le_thm (a : ℕ) : M a ≤ a * (a + 1) / 2 := by
  refine csSup_le (M_set_nonempty a) fun n hn => ?_
  have hn' : ∃ A : Finset ℤ, A.card = n ∧ A.maxAPFreeCard 3 ≤ a := hn
  obtain ⟨A, rfl, hA⟩ := hn'
  have h := two_mul_card_le_of_level_le hA
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)

/-- The maximum in `M` is attained by a host. -/
theorem M_attained (a : ℕ) : ∃ A : Finset ℤ, A.card = M a ∧ A.maxAPFreeCard 3 ≤ a :=
  Nat.sSup_mem (M_set_nonempty a) (M_bddAbove a)

/-- **The criterion through `M`** (Lemma 3 (1) of the deficient-hosts notes).
`G 3 N ≤ a` exactly when `M a ≥ N`. -/
theorem G_three_le_iff_thm (N a : ℕ) : G 3 N ≤ a ↔ N ≤ M a := by
  constructor
  · intro h
    obtain ⟨A, hA, hAmax⟩ := G_attained 3 N
    rw [← hAmax] at h
    rw [← hA]
    exact le_M h
  · intro h
    obtain ⟨A, hAcard, hAf⟩ := M_attained a
    rw [← hAcard] at h
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq h
    exact (G_three_le_maxAPFreeCard hBcard).trans ((maxAPFreeCard_mono hBA).trans hAf)

/-- **The lag criterion through `M`** (Lemma 3 (2) of the deficient-hosts notes).
For `j ≤ R 3 N`, the lag `R 3 N - G 3 N` of the size `N` is at
least `j` exactly when `M (R 3 N - j) ≥ N`. -/
theorem lag_of_size_ge_iff_thm (N j : ℕ) (hj : j ≤ R 3 N) :
    R 3 N - G 3 N ≥ j ↔ N ≤ M (R 3 N - j) := by
  have aux : ∀ r g j : ℕ, g ≤ r → j ≤ r → (r - g ≥ j ↔ g ≤ r - j) := by
    intro r g j h1 hj
    omega
  rw [← G_three_le_iff_thm (N := N) (a := R 3 N - j)]
  exact aux _ _ _ (G_three_le_R N) hj

/-- A corollary in the contrapositive form: when `a (a + 1) < 2 N` no host of `N` points has level
`a`, so `N > M a`. -/
theorem M_lt_of_two_mul_lt {N a : ℕ} (h : a * (a + 1) < 2 * N) : M a < N := by
  rw [← not_le]
  intro hle
  have := G_three_le_iff_thm N a |>.mpr hle
  have := G_three_gt_of_two_mul_lt h
  omega

/-! ### Lag and deficiency -/

/-- The lag of a host: how far its largest progression-free subset is below the largest one of
the interval with as many points. It is an integer; `lag_nonneg_iff` says when it is at least `0`. -/
noncomputable def lag (A : Finset ℤ) : ℤ := (R 3 A.card : ℤ) - A.maxAPFreeCard 3

/-- A size `N` is deficient when some set of `N` integers has a smaller largest progression-free
subset than the interval `{1, …, N}`. -/
def Deficient (N : ℕ) : Prop := G 3 N < R 3 N

theorem lag_nonneg_iff (A : Finset ℤ) : 0 ≤ lag A ↔ A.maxAPFreeCard 3 ≤ R 3 A.card := by
  simp [lag]

theorem lag_pos_iff (A : Finset ℤ) : 0 < lag A ↔ A.maxAPFreeCard 3 < R 3 A.card := by
  simp [lag]

/-- The lag of a size: `R 3 N - G 3 N`. -/
theorem lag_of_attained (N : ℕ) :
    ∃ A : Finset ℤ, A.card = N ∧ lag A = ((R 3 N - G 3 N : ℕ) : ℤ) := by
  obtain ⟨A, hA, hAmax⟩ := G_attained 3 N
  refine ⟨A, hA, ?_⟩
  simp only [lag, hAmax, hA, Nat.cast_sub (G_three_le_R N)]

/-- **A size is deficient exactly when some host of that size has positive lag.** -/
theorem deficient_iff (N : ℕ) : Deficient N ↔ ∃ A : Finset ℤ, A.card = N ∧ 0 < lag A := by
  constructor
  · intro h
    obtain ⟨A, hA, hlag⟩ := lag_of_attained N
    refine ⟨A, hA, ?_⟩
    rw [hlag]
    have := G_three_le_R N
    simp only [Deficient] at h
    omega
  · rintro ⟨A, hA, hpos⟩
    have h1 := G_three_le_maxAPFreeCard hA
    rw [lag_pos_iff, hA] at hpos
    exact lt_of_le_of_lt h1 hpos

theorem deficient_of_pos_lag {A : Finset ℤ} (hpos : 0 < lag A) : Deficient A.card :=
  deficient_iff _ |>.mpr ⟨A, rfl, hpos⟩

/-- The deficient sizes proved in `Erdos201/SmallHosts.lean`. -/
theorem deficient_sizes_thm : Deficient 5 ∧ Deficient 11 ∧ Deficient 13 ∧ Deficient 14 ∧ Deficient 16 :=
  ⟨deficient_five, deficient_eleven, deficient_thirteen, deficient_fourteen, deficient_sixteen⟩

/-! ### The doubling law is false -/

/-- **The naive doubling law is false** (Proposition 15 of the deficient-hosts notes).
The law "if `R 3 (2N) < 2 R 3 N` then
`G 3 (2N) < R 3 (2N)`" is false: at `N = 2`, `R 3 4 = 3 < 4 = 2 R 3 2` but `G 3 4 = R 3 4 = 3`. -/
theorem doubling_law_refuted_thm :
    ¬ (∀ N : ℕ, R 3 (2 * N) < 2 * R 3 N → G 3 (2 * N) < R 3 (2 * N)) := by
  intro h
  have h1 := h 2 (by rw [R_three_four, R_three_two]; decide)
  rw [G_three_four, R_three_four] at h1
  exact lt_irrefl _ h1

/-- The counterexample `N = 2` of Proposition 10, spelled out. -/
theorem doubling_law_counterexample_two_thm :
    R 3 (2 * 2) < 2 * R 3 2 ∧ G 3 (2 * 2) = R 3 (2 * 2) := by
  rw [R_three_four, R_three_two, G_three_four]; decide

/-- The second counterexample of Proposition 10, `N = 4`: `R 3 8 = 4 < 6 = 2 R 3 4` and `G 3 8 = 4`. -/
theorem doubling_law_counterexample_four_thm :
    R 3 (2 * 4) < 2 * R 3 4 ∧ G 3 (2 * 4) = R 3 (2 * 4) := by
  rw [R_three_eight, R_three_four, G_three_eight]; decide

/-- The second counterexample rests on the quadratic bound alone: `G 3 8 ≥ 4` is
`G_three_gt_of_two_mul_lt`, and `R 3 8 = 4`. -/
theorem doubling_law_counterexample_four_thm' : R 3 8 < 2 * R 3 4 ∧ 4 ≤ G 3 8 := by
  rw [R_three_eight, R_three_four]
  exact ⟨by decide, by
    have := G_three_gt_of_two_mul_lt (a := 3) (N := 8) (by decide)
    omega⟩

end Erdos201

end
