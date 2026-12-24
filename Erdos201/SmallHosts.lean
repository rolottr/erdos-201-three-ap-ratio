module

public import Erdos201.Hosts
public import Erdos201.Search

/-!
# Small deficient hosts, checked by the kernel

The sizes `5`, `11`, `13`, `14` and `16` are deficient: some set of that many integers has a
smaller largest progression-free subset than the interval `{1, …, N}`. The hosts are the public
sets of the repository of the separations (the sets of levels `3`, `5`, `6` and `7`; the host of
`14` points is the one of `16` points without `7` and `13`), and the interval values
`R 3 N = 4, 6, 7, 8, 8` are the first values of the table of `R 3`.

Everything here is decided by the kernel alone:

* a lower bound for a level or for `R 3 N` is an explicit subset, and `decide` checks that it is
  progression-free (`ThreeAPFree.instDecidable`);
* an upper bound is a `false` answer of the complete search of `Erdos201/Search.lean`
  (`Search.maxAPFreeCard_lt`), evaluated by `decide`.

So each theorem below is a proof whose only computational part is the kernel's evaluation of a
small search. For `5`, `11`, `4` and `8` the quadratic bound of `Erdos201/Hosts.lean` supplies the
matching lower bound for `G 3`, so the values are exact.
-/

@[expose] public section

namespace Erdos201
open Finset

/-! ### The interval as a list -/

/-- The interval `{1, …, N}` as a list, for the search. -/
def intervalList (N : ℕ) : List ℤ := (List.range N).map fun i => ((i : ℕ) : ℤ) + 1

theorem mem_intervalList {N : ℕ} {x : ℤ} (h1 : 1 ≤ x) (hN : x ≤ (N : ℤ)) : x ∈ intervalList N := by
  refine List.mem_map.mpr ⟨(x - 1).toNat, ?_, ?_⟩
  · have hx : 0 ≤ x - 1 := by omega
    rw [List.mem_range, Int.toNat_lt hx]
    omega
  · rw [Int.toNat_sub_of_le h1]
    omega

/-- If the search finds no progression-free `k`-subset of `{1, …, N}`, then `R 3 N < k`. -/
theorem R_three_lt_of_search (N k : ℕ) (h : Search.go [] k (intervalList N) = false) :
    R 3 N < k := by
  have := Search.maxAPFreeCard_lt (A := Icc (1 : ℤ) N)
    (fun x hx => mem_intervalList (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2) h
  rwa [R_three_eq]

theorem R_three_ge_of_free {N k : ℕ} {W : Finset ℤ} (hW : W ⊆ Icc (1 : ℤ) N)
    (hfree : ThreeAPFree (W : Set ℤ)) (hcard : W.card = k) : k ≤ R 3 N := by
  rw [← hcard]
  exact le_R_three_of_subset hW hfree

/-! ### `R 3 N` for `N = 2, 4, 5, 8, 11, 13, 14, 16` -/

theorem R_three_two : R 3 2 = 2 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 2 3 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2}) (by decide) (by decide) rfl

theorem R_three_four : R 3 4 = 3 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 4 4 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2, 4}) (by decide) (by decide) rfl

theorem R_three_five_thm : R 3 5 = 4 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 5 5 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2, 4, 5}) (by decide) (by decide) rfl

theorem R_three_eight : R 3 8 = 4 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 8 5 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2, 4, 5}) (by decide) (by decide) rfl

theorem R_three_eleven_thm : R 3 11 = 6 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 11 7 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2, 4, 5, 10, 11}) (by decide) (by decide) rfl

theorem R_three_thirteen_thm : R 3 13 = 7 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 13 8 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2, 4, 5, 10, 11, 13}) (by decide) (by decide) rfl

theorem R_three_fourteen_thm : R 3 14 = 8 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 14 9 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2, 4, 5, 10, 11, 13, 14}) (by decide) (by decide) rfl

theorem R_three_sixteen_thm : R 3 16 = 8 := by
  refine le_antisymm ?_ ?_
  · have := R_three_lt_of_search 16 9 (by decide)
    omega
  · exact R_three_ge_of_free (W := {1, 2, 4, 5, 10, 11, 13, 14}) (by decide) (by decide) rfl

/-! ### The hosts -/

/-- The public set of `5` points and level `3`: `0, 3, 5, 6, 7`. -/
def hostN5 : Finset ℤ := {0, 3, 5, 6, 7}

/-- The public set of `11` points and level `5`: `0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18`. -/
def hostN11 : Finset ℤ := {0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18}

/-- The public set of `13` points and level `6`: `0, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22`. -/
def hostN13 : Finset ℤ := {0, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22}

/-- The public set of `16` points and level `7`: `0, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24`. -/
def hostN16 : Finset ℤ := {0, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24}

/-- The host of `14` points: the set of `16` points without `7` and `13`. -/
def hostN14 : Finset ℤ := {0, 2, 4, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24}

theorem hostN5_card : hostN5.card = 5 := by decide
theorem hostN11_card : hostN11.card = 11 := by decide
theorem hostN13_card : hostN13.card = 13 := by decide
theorem hostN14_card : hostN14.card = 14 := by decide
theorem hostN16_card : hostN16.card = 16 := by decide

theorem hostN14_subset : hostN14 ⊆ hostN16 := by decide

theorem hostN5_le : hostN5.maxAPFreeCard 3 ≤ 3 := by
  have hmem : ∀ x ∈ hostN5, x ∈ [0, 3, 5, 6, 7] := by
    intro x hx
    simp only [hostN5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  have := Search.maxAPFreeCard_lt (k := 4) (A := hostN5) hmem (by decide)
  omega

theorem hostN11_le : hostN11.maxAPFreeCard 3 ≤ 5 := by
  have hmem : ∀ x ∈ hostN11, x ∈ [0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18] := by
    intro x hx
    simp only [hostN11, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have := Search.maxAPFreeCard_lt (k := 6) (A := hostN11) hmem (by decide)
  omega

theorem hostN13_le : hostN13.maxAPFreeCard 3 ≤ 6 := by
  have hmem : ∀ x ∈ hostN13, x ∈ [0, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22] := by
    intro x hx
    simp only [hostN13, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have := Search.maxAPFreeCard_lt (k := 7) (A := hostN13) hmem (by decide)
  omega

theorem hostN16_le : hostN16.maxAPFreeCard 3 ≤ 7 := by
  have hmem : ∀ x ∈ hostN16, x ∈ [0, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24] := by
    intro x hx
    simp only [hostN16, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have := Search.maxAPFreeCard_lt (k := 8) (A := hostN16) hmem (by decide)
  omega

theorem hostN5_ge : 3 ≤ hostN5.maxAPFreeCard 3 := by
  simpa using card_le_maxAPFreeCard (t := {0, 3, 5}) (s := hostN5) (by decide)
    ((isAPOfLengthFree_three_iff _).mpr (by decide))

theorem hostN11_ge : 5 ≤ hostN11.maxAPFreeCard 3 := by
  simpa using card_le_maxAPFreeCard (t := {0, 2, 6, 8, 9}) (s := hostN11) (by decide)
    ((isAPOfLengthFree_three_iff _).mpr (by decide))

theorem hostN13_ge : 6 ≤ hostN13.maxAPFreeCard 3 := by
  simpa using card_le_maxAPFreeCard (t := {0, 4, 6, 9, 10, 13}) (s := hostN13) (by decide)
    ((isAPOfLengthFree_three_iff _).mpr (by decide))

theorem hostN16_ge : 7 ≤ hostN16.maxAPFreeCard 3 := by
  simpa using card_le_maxAPFreeCard (t := {0, 2, 7, 8, 10, 11, 24}) (s := hostN16) (by decide)
    ((isAPOfLengthFree_three_iff _).mpr (by decide))

theorem hostN5_level : hostN5.maxAPFreeCard 3 = 3 := le_antisymm hostN5_le hostN5_ge
theorem hostN11_level : hostN11.maxAPFreeCard 3 = 5 := le_antisymm hostN11_le hostN11_ge
theorem hostN13_level : hostN13.maxAPFreeCard 3 = 6 := le_antisymm hostN13_le hostN13_ge
theorem hostN16_level : hostN16.maxAPFreeCard 3 = 7 := le_antisymm hostN16_le hostN16_ge

/-! ### The separations -/

theorem G_three_five_thm : G 3 5 = 3 :=
  le_antisymm (G_three_le_maxAPFreeCard hostN5_card |>.trans hostN5_le)
    (by
      have := G_three_gt_of_two_mul_lt (a := 2) (N := 5) (by decide)
      omega)

theorem G_three_eleven_thm : G 3 11 = 5 :=
  le_antisymm (G_three_le_maxAPFreeCard hostN11_card |>.trans hostN11_le)
    (by
      have := G_three_gt_of_two_mul_lt (a := 4) (N := 11) (by decide)
      omega)

theorem G_three_four : G 3 4 = 3 :=
  le_antisymm (G_three_le_R 4 |>.trans R_three_four.le)
    (by
      have := G_three_gt_of_two_mul_lt (a := 2) (N := 4) (by decide)
      omega)

theorem G_three_eight : G 3 8 = 4 :=
  le_antisymm (G_three_le_R 8 |>.trans R_three_eight.le)
    (by
      have := G_three_gt_of_two_mul_lt (a := 3) (N := 8) (by decide)
      omega)

theorem G_three_thirteen_le_thm : G 3 13 ≤ 6 :=
  (G_three_le_maxAPFreeCard hostN13_card).trans hostN13_le

theorem G_three_fourteen_le_thm : G 3 14 ≤ 7 :=
  (G_three_le_maxAPFreeCard hostN14_card).trans (maxAPFreeCard_mono hostN14_subset) |>.trans
    hostN16_le

theorem G_three_sixteen_le_thm : G 3 16 ≤ 7 :=
  (G_three_le_maxAPFreeCard hostN16_card).trans hostN16_le

/-- **`5` is a deficient size.** -/
theorem deficient_five : G 3 5 < R 3 5 := by rw [G_three_five_thm, R_three_five_thm]; decide

/-- **`11` is a deficient size.** -/
theorem deficient_eleven : G 3 11 < R 3 11 := by rw [G_three_eleven_thm, R_three_eleven_thm]; decide

/-- **`13` is a deficient size.** -/
theorem deficient_thirteen : G 3 13 < R 3 13 := by
  rw [R_three_thirteen_thm]
  have := G_three_thirteen_le_thm
  omega

/-- **`14` is a deficient size.** -/
theorem deficient_fourteen : G 3 14 < R 3 14 := by
  rw [R_three_fourteen_thm]
  have := G_three_fourteen_le_thm
  omega

/-- **`16` is a deficient size.** -/
theorem deficient_sixteen : G 3 16 < R 3 16 := by
  rw [R_three_sixteen_thm]
  have := G_three_sixteen_le_thm
  omega

end Erdos201

end
