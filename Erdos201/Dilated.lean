module

public import Erdos201.Level

/-!
# Dilated hosts: the reduced form, the pair bound, and two-sided parity sets

A *dilated host* is a set `2V ∪ C` where `V` is a finite set of integers and `C` a set of odd
integers. This module proves the structure theorems for them. The *deficient-hosts notes* are
`docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` (version 0.1.0); the pair bound and its clique-cover form
are not in them and are first published here.

* **The reduced form (Lemma 5 of the deficient-hosts notes).** For a set `S` of centres, `reduced V S` is the
  largest size of a progression-free subset `W ⊆ V` that *avoids* `S` (`Avoids`): no pair of `W`
  has its sum in `S`, and no element of `W` is the midpoint `(c + c') / 4` of two distinct centres
  whose sum is divisible by `4`. Then `f(2V ∪ C)` is the largest `|S| + reduced V S` over the
  progression-free `S ⊆ C` (`maxAPFreeCard_reduced`).
* **The pair bound (first published here).** If `f(2V ∪ C) = f(V)`, every centre `c ∈ C` is
  sum-blocking (`reduced V {c} + 1 ≤ f(V)`), no two distinct centres keep a free subset of `V`
  with `f(V) - 1` elements (`reduced V {c, c'} + 2 ≤ f(V)`), and `|C|` is at most the number of
  parts of any cover of the centres by cliques of certified pairs (`pair_bound_clique_cover_thm`, the
  clique-cover form of the pair bound).
* **Two-sided parity sets (Lemma 14 (1) of the deficient-hosts notes).** For `2A ∪ (2B + 1)`, `f` is the largest
  `|W_A| + |W_B|` over free sets under two cross-constraints (`ParityOk`,
  `maxAPFreeCard_twoSided`); it is at most `f(A) + f(B)`, and the inequality can be strict: for
  `A = B = {0, 1}`, `f({0, 1, 2, 3}) = 3 < 4`.
-/

@[expose] public section

namespace Erdos201
open Finset

/-! ### The reduced form -/

/-- `W` avoids the set `S` of centres: no pair `x < z` of `W` has its sum in `S`, and no element
of `W` is the midpoint `(c + c') / 4` of two distinct elements of `S` with `4 ∣ c + c'`. -/
def Avoids (S W : Finset ℤ) : Prop :=
  (∀ x ∈ W, ∀ z ∈ W, x < z → ∀ y ∈ S, x + z ≠ y) ∧
    (∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → (c + c') % 4 = 0 → ∀ w ∈ W, (c + c') / 4 ≠ w)

/-- `reduced V S`: the largest size of a progression-free subset of `V` that avoids `S`. -/
noncomputable def reduced (V S : Finset ℤ) : ℕ := by
  classical
  exact ((V.powerset.filter fun W => ThreeAPFree ((W : Finset ℤ) : Set ℤ) ∧ Avoids S W).sup Finset.card)

theorem le_reduced {V S W : Finset ℤ} (hW : W ⊆ V) (hfree : ThreeAPFree ((W : Set ℤ)))
    (havoid : Avoids S W) : W.card ≤ reduced V S := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW, hfree, havoid⟩)

theorem reduced_le {V S : Finset ℤ} {n : ℕ}
    (h : ∀ W ⊆ V, ThreeAPFree ((W : Set ℤ)) → Avoids S W → W.card ≤ n) : reduced V S ≤ n := by
  classical
  refine Finset.sup_le ?_
  intro W hW
  obtain ⟨hWV, hfree, havoid⟩ := Finset.mem_filter.mp hW
  exact h W (Finset.mem_powerset.mp hWV) hfree havoid

theorem empty_avoids (S : Finset ℤ) : Avoids S (∅ : Finset ℤ) :=
  ⟨fun x hx => absurd hx (Finset.notMem_empty x),
    fun _ _ _ _ _ _ w hw => absurd hw (Finset.notMem_empty w)⟩

/-- Every set avoids the empty set of centres. -/
theorem avoids_empty_set (W : Finset ℤ) : Avoids ∅ W :=
  ⟨fun _ _ _ _ _ y hy => absurd hy (Finset.notMem_empty y),
    fun c hc => absurd hc (Finset.notMem_empty c)⟩

/-- The reduced value for no centre is the level of `V`. -/
theorem reduced_empty (V : Finset ℤ) : reduced V ∅ = V.maxAPFreeCard 3 := by
  apply le_antisymm
  · refine reduced_le ?_
    intro W hW hfree _
    exact card_le_maxAPFreeCard hW ((isAPOfLengthFree_three_iff _).mpr hfree)
  · obtain ⟨W, hW, hcard, hfree⟩ := maxAPFreeCard_attained V
    rw [← hcard]
    exact le_reduced hW hfree (avoids_empty_set W)

/-- Elements of `2V` are even. -/
theorem even_of_mem_image_two {V : Finset ℤ} {x : ℤ} (hx : x ∈ V.image (fun v => 2 * v)) :
    x % 2 = 0 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  simp

theorem two_mul_ediv_two_of_even {x : ℤ} (hx : x % 2 = 0) : 2 * (x / 2) = x := by
  have := hx
  omega

/-- **A free set of `V` that avoids free centres gives a free set of the dilated host.** -/
theorem free_of_avoids {S C W : Finset ℤ} (hS : S ⊆ C)
    (hC : ∀ c ∈ C, c % 2 = 1) (hfreeW : ThreeAPFree ((W : Set ℤ)))
    (hfreeS : ThreeAPFree ((S : Set ℤ))) (havoid : Avoids S W) :
    ThreeAPFree ((((W.image (fun v => 2 * v)) ∪ S : Finset ℤ)) : Set ℤ) := by
  have hodd : ∀ u ∈ S, u % 2 = 1 := fun u hu => hC u (hS hu)
  intro x hx y hy z hz heq
  have hxE : (∃ a ∈ W, x = 2 * a) ∨ x ∈ S := by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr h
  have hyE : (∃ b ∈ W, y = 2 * b) ∨ y ∈ S := by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with h | h
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr h
  have hzE : (∃ c ∈ W, z = 2 * c) ∨ z ∈ S := by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h | h
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr h
  rcases hxE with ⟨a, ha, rfl⟩ | hxS <;> rcases hyE with ⟨b, hb, rfl⟩ | hyS <;>
    rcases hzE with ⟨c, hc, rfl⟩ | hzS
  · -- even, even, even
    exact congrArg (fun u => 2 * u)
      (hfreeW (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hc) (by linarith))
  · -- even, even, odd
    exfalso
    have := hodd z hzS
    omega
  · -- even, odd, even
    exfalso
    have hyodd := hodd y hyS
    have hne : a ≠ c := by
      intro hac
      rw [hac] at heq
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact havoid.1 a ha c hc hlt y hyS (by linarith)
    · exact havoid.1 c hc a ha hlt y hyS (by linarith)
  · -- even, odd, odd
    exfalso
    have := hodd y hyS
    have := hodd z hzS
    omega
  · -- odd, even, even
    exfalso
    have := hodd x hxS
    omega
  · -- odd, even, odd
    exfalso
    have hxodd := hodd x hxS
    have hzodd := hodd z hzS
    have hsum : x + z = 4 * b := by linarith
    have hne : x ≠ z := by
      intro hac
      rw [hac] at hsum
      omega
    have hdvd : (x + z) % 4 = 0 := by
      rw [hsum, Int.mul_emod_right]
    have hmid : (x + z) / 4 = b := by
      rw [hsum, Int.mul_ediv_cancel_left _ four_ne_zero]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact havoid.2 x hxS z hzS hne hdvd b hb hmid
    · exact havoid.2 z hzS x hxS (Ne.symm hne) (by rw [add_comm]; exact hdvd) b hb (by
        rw [add_comm]; exact hmid)
  · -- odd, odd, even
    exfalso
    have := hodd x hxS
    have := hodd y hyS
    omega
  · -- odd, odd, odd
    exact hfreeS hxS hyS hzS heq

/-- **The reduced form of a dilated host** (Lemma 5 of the deficient-hosts notes).
For a set `C` of odd integers,
`f(2V ∪ C)` is the largest `|S| + reduced V S` over the progression-free subsets `S` of `C`. -/
theorem maxAPFreeCard_reduced (V : Finset ℤ) {C : Finset ℤ} (hC : ∀ c ∈ C, c % 2 = 1) :
    ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 =
      (C.powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ))).sup
        (fun S => S.card + reduced V S) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hcU, hfU⟩ :=
      maxAPFreeCard_attained ((V.image (fun v => 2 * v)) ∪ C)
    -- the odd part `S` and the halved even part `W` of `U`
    have hSsub : U ∩ C ⊆ C := inter_subset_right
    have hSfree : ThreeAPFree (((U ∩ C : Finset ℤ) : Set ℤ)) :=
      hfU.mono (Finset.coe_subset.mpr inter_subset_left)
    have hmemW : ∀ u ∈ (U ∩ V.image (fun v => 2 * v) : Finset ℤ), u / 2 ∈ (U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2) :=
      fun u hu => Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hWsub : (U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2) ⊆ V := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      rw [← hxa, Int.mul_ediv_cancel_left _ two_ne_zero]
      exact ha
    have hback : ∀ u ∈ (U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2), 2 * u ∈ U := by
      intro u hu
      obtain ⟨x, hx, hux⟩ := Finset.mem_image.mp hu
      have hx2 : 2 * (x / 2) = x := two_mul_ediv_two_of_even (even_of_mem_image_two (Finset.mem_inter.mp hx).2)
      have : 2 * u = x := by rw [← hux]; exact hx2
      rw [this]
      exact (Finset.mem_inter.mp hx).1
    have himg : ((U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2)).image (fun u => 2 * u) =
        U ∩ V.image (fun v => 2 * v) := by
      ext x
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, hux⟩
        rw [← hux]
        exact Finset.mem_inter.mpr ⟨hback u hu, Finset.mem_image.mpr ⟨u, hWsub hu, rfl⟩⟩
      · intro hx
        exact ⟨x / 2, hmemW x hx, two_mul_ediv_two_of_even (even_of_mem_image_two (Finset.mem_inter.mp hx).2)⟩
    have hWfree : ThreeAPFree (((U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2) : Set ℤ)) := by
      refine (ThreeAPFree_image_iff (fun a b h => mul_left_cancel₀ two_ne_zero h) ?_).mp ?_
      · intro x y z
        constructor <;> intro h <;> linarith [h]
      · rw [himg]
        exact hfU.mono (Finset.coe_subset.mpr (Finset.inter_subset_left))
    have hWcard : ((U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2)).card =
        (U ∩ V.image (fun v => 2 * v)).card := by
      refine Finset.card_image_iff.mpr ?_
      intro a ha b hb hab
      simp only [] at hab
      have ha2 : 2 * (a / 2) = a :=
        two_mul_ediv_two_of_even (even_of_mem_image_two (Finset.mem_inter.mp (Finset.mem_coe.mp ha)).2)
      have hb2 : 2 * (b / 2) = b :=
        two_mul_ediv_two_of_even (even_of_mem_image_two (Finset.mem_inter.mp (Finset.mem_coe.mp hb)).2)
      rw [← ha2, ← hb2, hab]
    have havoid : Avoids (U ∩ C) ((U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2)) := by
      refine ⟨?_, ?_⟩
      · intro x hx z hz hlt y hy hxy
        have hy' : y ∈ U ∩ C := hy
        have hyodd : y % 2 = 1 := hC y (Finset.mem_inter.mp hy').2
        have heq' : 2 * x + 2 * z = y + y := by linarith [hxy]
        have hxy' : 2 * x ≠ y := by
          intro hc
          omega
        exact hxy' (hfU (Finset.mem_coe.mpr (hback x hx)) (Finset.mem_coe.mpr (Finset.mem_inter.mp hy').1)
          (Finset.mem_coe.mpr (hback z hz)) heq')
      · intro c hc c' hc' hne hdvd w hw hwm
        have hcodd : c % 2 = 1 := hC c (Finset.mem_inter.mp hc).2
        have heq' : c + c' = 2 * w + 2 * w := by
          have h4 : 4 * ((c + c') / 4) = c + c' := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd)
          have : 4 * w = c + c' := by linarith [hwm]
          nlinarith [this]
        have hne' : c ≠ 2 * w := by
          intro hcc
          have : c % 2 = 0 := by rw [hcc]; simp
          omega
        exact hne' (hfU (Finset.mem_coe.mpr (Finset.mem_inter.mp hc).1) (Finset.mem_coe.mpr (hback w hw))
          (Finset.mem_coe.mpr (Finset.mem_inter.mp hc').1) heq')
    have hcardU : U.card = (U ∩ C).card + ((U ∩ V.image (fun v => 2 * v)).image (fun x => x / 2)).card := by
      have hsplit : U = (U ∩ C) ∪ (U ∩ V.image (fun v => 2 * v)) := by
        ext x
        simp only [mem_union, mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hU hx) with h | h
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
          · exact hx
          · exact hx
      have hdis : Disjoint (U ∩ C) (U ∩ V.image (fun v => 2 * v)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have h1 : a % 2 = 1 := hC a (Finset.mem_inter.mp ha1).2
        have h2 : a % 2 = 0 := even_of_mem_image_two (Finset.mem_inter.mp ha2).2
        omega
      conv_lhs => rw [hsplit]
      rw [Finset.card_union_of_disjoint hdis, hWcard]
    have hmem : U ∩ C ∈ C.powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSfree⟩
    rw [← hcU, hcardU]
    exact Finset.le_sup_of_le hmem
      (Nat.add_le_add_left (le_reduced hWsub hWfree havoid) (U ∩ C).card)
  · refine Finset.sup_le ?_
    intro S hS
    obtain ⟨hSC, hfreeS⟩ := Finset.mem_filter.mp hS
    have hne : ((V.powerset.filter fun W => ThreeAPFree ((W : Set ℤ)) ∧ Avoids S W) : Finset (Finset ℤ)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (empty_subset _), by simp, empty_avoids S⟩⟩
    obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image _ hne (f := Finset.card)
    obtain ⟨hWV, hfreeW, havoid⟩ := Finset.mem_filter.mp hW
    have hWsub' : W ⊆ V := Finset.mem_powerset.mp hWV
    have hred : reduced V S = W.card := by
      refine le_antisymm (reduced_le ?_) (le_reduced hWsub' hfreeW havoid)
      intro W' hW'V hfreeW' havoidW'
      exact hmax W' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW'V, hfreeW', havoidW'⟩)
    have hSC' : S ⊆ C := Finset.mem_powerset.mp hSC
    have hfree : ThreeAPFree ((((W.image (fun v => 2 * v)) ∪ S : Finset ℤ)) : Set ℤ) :=
      free_of_avoids hSC' hC hfreeW hfreeS havoid
    have hsubA : W.image (fun v => 2 * v) ⊆ V.image (fun v => 2 * v) :=
      Finset.image_subset_image hWsub'
    have hsub : W.image (fun v => 2 * v) ∪ S ⊆ V.image (fun v => 2 * v) ∪ C := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_union_left _ (hsubA h)
      · exact Finset.mem_union_right _ (hSC' h)
    have hcard : (W.image (fun v => 2 * v) ∪ S).card = W.card + S.card := by
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun a b h => by nlinarith [h])]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : x % 2 = 0 := even_of_mem_image_two hx1
        have h2 : x % 2 = 1 := hC x (hSC' hx2)
        omega
    rw [hred, Nat.add_comm, ← hcard]
    exact card_le_maxAPFreeCard hsub ((isAPOfLengthFree_three_iff _).mpr hfree)

/-! ### One centre -/

/-- **One centre.** For an odd `c`, `f(2V ∪ {c})` is the larger of
`f(V)` and `1 + reduced V {c}`: an odd centre is blocked for `2V` exactly when no maximum free set
of `V` avoids it. -/
theorem maxAPFreeCard_single_centre (V : Finset ℤ) {c : ℤ} (hc : c % 2 = 1) :
    ((V.image (fun v => 2 * v)) ∪ {c}).maxAPFreeCard 3 =
      max (V.maxAPFreeCard 3) ((reduced V {c} : ℕ) + 1) := by
  classical
  rw [maxAPFreeCard_reduced V (fun d hd => by rw [Finset.mem_singleton.mp hd]; exact hc)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le ?_
    intro S hS
    obtain ⟨hS1, _⟩ := Finset.mem_filter.mp hS
    have hS1' : S ⊆ {c} := Finset.mem_powerset.mp hS1
    rcases Finset.eq_empty_or_nonempty S with h | hne
    · subst h
      simp only [Finset.card_empty, zero_add, reduced_empty]
      exact le_max_left _ _
    · obtain ⟨x, hx⟩ := hne
      have hcS : c ∈ S := by
        have hs : x = c := Finset.mem_singleton.mp (hS1' hx)
        rw [← hs]
        exact hx
      have hS2 : S = {c} := by
        ext x
        constructor
        · intro hx
          exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp (hS1' hx))
        · intro hx
          rw [Finset.mem_singleton.mp hx]
          exact hcS
      subst hS2
      have := le_max_right (V.maxAPFreeCard 3) ((reduced V {c} : ℕ) + 1)
      simp only [Finset.card_singleton]
      omega
  · refine max_le ?_ ?_
    · have h1 : (∅ : Finset ℤ) ∈ ({c} : Finset ℤ).powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (empty_subset _), by simp⟩
      have := Finset.le_sup (f := fun S : Finset ℤ => S.card + reduced V S) h1
      rw [Finset.card_empty, zero_add, reduced_empty] at this
      exact this
    · have h2 : ({c} : Finset ℤ) ∈ ({c} : Finset ℤ).powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_refl _), threeAPFree_of_card_le_two (by simp)⟩
      have := Finset.le_sup (f := fun S : Finset ℤ => S.card + reduced V S) h2
      rw [Finset.card_singleton] at this
      exact (Nat.add_comm _ _).le.trans this

/-- For an odd `c`, `f(2V ∪ {c}) = f(V)` exactly when `reduced V {c} + 1 ≤ f(V)`: the centre is
blocked for `2V`. -/
theorem single_centre_blocked_iff_thm (V : Finset ℤ) {c : ℤ} (hc : c % 2 = 1) :
    ((V.image (fun v => 2 * v)) ∪ {c}).maxAPFreeCard 3 = V.maxAPFreeCard 3 ↔
      (reduced V {c} : ℕ) + 1 ≤ V.maxAPFreeCard 3 := by
  rw [maxAPFreeCard_single_centre V hc]
  omega

/-! ### The pair bound -/

/-- **The pair bound** (first published here). If `f(2V ∪ C) = f(V)` for a set `C` of odd
centres, then every centre is blocked for `2V` (`reduced V {c} + 1 ≤ f(V)`) and no two distinct
centres leave a free subset of `V` with `f(V) - 1` elements avoiding both (`reduced V {c, c'} + 2 ≤
f(V)`). -/
theorem pair_bound_thm (V : Finset ℤ) {C : Finset ℤ} (hC : ∀ c ∈ C, c % 2 = 1)
    (h : ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 = V.maxAPFreeCard 3) :
    (∀ c ∈ C, (reduced V {c} : ℕ) + 1 ≤ V.maxAPFreeCard 3) ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → (reduced V {c, c'} : ℕ) + 2 ≤ V.maxAPFreeCard 3) := by
  classical
  have hsup : ∀ S ∈ C.powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ)),
      S.card + reduced V S ≤ V.maxAPFreeCard 3 := by
    intro S hS
    calc S.card + reduced V S
        ≤ ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 := by
          rw [maxAPFreeCard_reduced V (C := C) hC]
          exact Finset.le_sup (f := fun S : Finset ℤ => S.card + reduced V S) hS
      _ = V.maxAPFreeCard 3 := h
  constructor
  · intro c hc
    have hmem : ({c} : Finset ℤ) ∈ C.powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa using hc),
        threeAPFree_of_card_le_two (by simp)⟩
    have := hsup {c} hmem
    rw [Finset.card_singleton] at this
    omega
  · intro c hc c' hc' hne
    have hsub : ({c, c'} : Finset ℤ) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hc
      · exact hc'
    have hmem : ({c, c'} : Finset ℤ) ∈ C.powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, threeAPFree_of_card_le_two Finset.card_le_two⟩
    have := hsup {c, c'} hmem
    rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton] at this
    omega

/-- **The clique-cover form of the pair bound** (first published here).
Under the hypothesis of the pair bound, if the
centres lie in `Vert` and `Vert` is covered by the parts `P ∈ Parts`, where every part is a clique
of certified pairs (any two distinct `c, c' ∈ P` have a free subset of `V` with `f(V) - 1` elements
avoiding both, that is `f(V) ≤ reduced V {c, c'} + 1`), then `|C| ≤ |Parts|`. -/
theorem pair_bound_clique_cover_thm (V : Finset ℤ) {C Vert : Finset ℤ} {Parts : Finset (Finset ℤ)}
    (hC : ∀ c ∈ C, c % 2 = 1)
    (h : ((V.image (fun v => 2 * v)) ∪ C).maxAPFreeCard 3 = V.maxAPFreeCard 3)
    (hCV : C ⊆ Vert) (hcover : ∀ c ∈ Vert, ∃ P ∈ Parts, c ∈ P)
    (hcert : ∀ P ∈ Parts, ∀ c ∈ P, ∀ c' ∈ P, c ≠ c' →
      V.maxAPFreeCard 3 ≤ (reduced V {c, c'} : ℕ) + 1) :
    C.card ≤ Parts.card := by
  classical
  obtain ⟨hb1, hb2⟩ := pair_bound_thm V hC h
  have hex : ∀ c : ℤ, ∃ P : Finset ℤ, c ∈ Vert → (c ∈ P ∧ P ∈ Parts) := by
    intro c
    by_cases hc : c ∈ Vert
    · obtain ⟨P, hP, hcm⟩ := hcover c hc
      exact ⟨P, fun _ => ⟨hcm, hP⟩⟩
    · exact ⟨∅, fun h => absurd h hc⟩
  set f : ℤ → Finset ℤ := fun c => (hex c).choose with hf
  have hfspec : ∀ c : ℤ, c ∈ Vert → c ∈ f c ∧ f c ∈ Parts := fun c hc => (hex c).choose_spec hc
  have hfP : ∀ c ∈ Vert, f c ∈ Parts := fun c hc => (hfspec c hc).2
  have hfc : ∀ c ∈ Vert, c ∈ f c := fun c hc => (hfspec c hc).1
  refine Finset.card_le_card_of_injOn (f := f) (fun c hc => hfP c (hCV hc)) ?_
  intro c₁ hc₁ c₂ hc₂ heq
  by_contra hne
  have hP := hcert (f c₁) (hfP c₁ (hCV hc₁)) c₁ (hfc c₁ (hCV hc₁)) c₂
    (by rw [heq]; exact hfc c₂ (hCV hc₂)) hne
  have hb := hb2 c₁ (Finset.mem_coe.mp hc₁) c₂ (Finset.mem_coe.mp hc₂) hne
  omega

/-! ### Two-sided parity sets -/

/-- The two cross-constraints of a two-sided parity set `2A ∪ (2B + 1)`: no pair `x < z` of `W_A`
has the sum `2y + 1` for `y ∈ W_B`, and no pair `y < y'` of `W_B` has `y + y' + 1 = 2x` for
`x ∈ W_A`. -/
def ParityOk (WA WB : Finset ℤ) : Prop :=
  (∀ x ∈ WA, ∀ z ∈ WA, x < z → ∀ y ∈ WB, x + z ≠ 2 * y + 1) ∧
    (∀ y ∈ WB, ∀ y' ∈ WB, y < y' → ∀ x ∈ WA, y + y' + 1 ≠ 2 * x)

/-- Avoiding the odd set `2B + 1` is exactly satisfying the two cross-constraints. -/
theorem avoids_parity_iff (WA WB : Finset ℤ) :
    Avoids (WB.image (fun y => 2 * y + 1)) WA ↔ ParityOk WA WB := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx z hz hlt y hy
      exact h1 x hx z hz hlt (2 * y + 1) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    · intro y hy y' hy' hlt x hx hcon
      have hc : (2 * y + 1) + (2 * y' + 1) = 4 * x := by linarith
      have hdvd : ((2 * y + 1) + (2 * y' + 1)) % 4 = 0 := by
        rw [hc, Int.mul_emod_right]
      have hmid : ((2 * y + 1) + (2 * y' + 1)) / 4 = x := by
        rw [hc, Int.mul_ediv_cancel_left _ four_ne_zero]
      have hyy : (2 : ℤ) * y + 1 ≠ 2 * y' + 1 := by linarith
      exact h2 (2 * y + 1) (Finset.mem_image.mpr ⟨y, hy, rfl⟩) (2 * y' + 1)
        (Finset.mem_image.mpr ⟨y', hy', rfl⟩) hyy hdvd x hx hmid
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx z hz hlt s hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      exact h1 x hx z hz hlt y hy
    · intro c hc c' hc' hne hdvd x hx hmid
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hc'
      have hyy : y ≠ y' := by
        intro hcc
        apply hne
        rw [hcc]
      have hcon : y + y' + 1 = 2 * x := by
        have hc4 : (2 * y + 1) + (2 * y' + 1) = 4 * x := by
          rw [← hmid, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd)]
        linarith
      rcases lt_or_gt_of_ne hyy with hlt | hlt
      · exact h2 y hy y' hy' hlt x hx hcon
      · exact h2 y' hy' y hy hlt x hx (by linarith)

open scoped Classical in
/-- **The value on a two-sided parity set** (Lemma 14 (1) of the deficient-hosts notes).
`f(2A ∪ (2B + 1))` is the
largest `|W_A| + |W_B|` over free sets `W_A ⊆ A`, `W_B ⊆ B` that satisfy the two cross-constraints. -/
theorem maxAPFreeCard_twoSided (A B : Finset ℤ) :
    ((A.image (fun x => 2 * x)) ∪ (B.image (fun y => 2 * y + 1))).maxAPFreeCard 3 =
      (Finset.sup ((A.powerset ×ˢ B.powerset).filter (fun p : Finset ℤ × Finset ℤ =>
        ThreeAPFree ((p.1 : Finset ℤ) : Set ℤ) ∧ ThreeAPFree ((p.2 : Finset ℤ) : Set ℤ) ∧
          ParityOk p.1 p.2)) (fun p => (p.1 : Finset ℤ).card + p.2.card)) := by
  classical
  have hodd : ∀ c ∈ B.image (fun y => 2 * y + 1), c % 2 = 1 := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    simp
  rw [maxAPFreeCard_reduced A hodd]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le ?_
    intro S hS
    obtain ⟨hSB, hfreeS⟩ := Finset.mem_filter.mp hS
    -- the preimage of `S` in `B`
    set WB := S.image (fun s => (s - 1) / 2) with hWB
    have hback : ∀ s ∈ S, 2 * ((s - 1) / 2) + 1 = s := by
      intro s hs
      have hsB : s ∈ B.image (fun y => 2 * y + 1) := Finset.mem_powerset.mp hSB hs
      obtain ⟨b, hb, hsb⟩ := Finset.mem_image.mp hsB
      rw [← hsb]
      simp
    have hWBsub : WB ⊆ B := by
      intro w hw
      obtain ⟨s, hs, hws⟩ := Finset.mem_image.mp hw
      have hsB : s ∈ B.image (fun y => 2 * y + 1) := Finset.mem_powerset.mp hSB hs
      obtain ⟨b, hb, hsb⟩ := Finset.mem_image.mp hsB
      have h1 : 2 * w + 1 = s := by rw [← hws]; exact hback s hs
      have h2 : 2 * w + 1 = 2 * b + 1 := by rw [h1]; exact hsb.symm
      have h3 : w = b := by linarith
      rw [h3]
      exact hb
    have himg : WB.image (fun y => 2 * y + 1) = S := by
      ext s
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨s', hs', hws⟩ := Finset.mem_image.mp hw
        rw [← hws, hback s' hs']
        exact hs'
      · intro hs
        exact ⟨(s - 1) / 2, Finset.mem_image.mpr ⟨s, hs, rfl⟩, hback s hs⟩
    have hWBfree : ThreeAPFree ((WB : Set ℤ)) := by
      refine (ThreeAPFree_image_iff (φ := fun y : ℤ => 2 * y + 1) (fun a b h => by linarith [h]) ?_).mp ?_
      · intro x y z
        constructor <;> intro h <;> nlinarith [h]
      · rw [himg]
        exact hfreeS
    have hne : (A.powerset.filter fun W : Finset ℤ => ThreeAPFree ((W : Finset ℤ) : Set ℤ) ∧ Avoids S W).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (empty_subset _), by simp, empty_avoids S⟩⟩
    obtain ⟨WA, hWA, hmax⟩ :=
      Finset.exists_max_image _ hne (f := fun W : Finset ℤ => W.card)
    obtain ⟨hWA', hfreeWA, havoid⟩ := Finset.mem_filter.mp hWA
    have hred : reduced A S = WA.card := by
      refine le_antisymm (reduced_le ?_) (le_reduced (Finset.mem_powerset.mp hWA') hfreeWA havoid)
      intro W' hW'A hfreeW' havoidW'
      exact hmax W' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW'A, hfreeW', havoidW'⟩)
    have hmem : (WA, WB) ∈ (A.powerset ×ˢ B.powerset).filter (fun p : Finset ℤ × Finset ℤ =>
        ThreeAPFree ((p.1 : Finset ℤ) : Set ℤ) ∧ ThreeAPFree ((p.2 : Finset ℤ) : Set ℤ) ∧
          ParityOk p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hWA', Finset.mem_powerset.mpr hWBsub⟩,
        hfreeWA, hWBfree, (avoids_parity_iff WA WB).mp (by rw [himg]; exact havoid)⟩
    rw [hred, ← himg, Finset.card_image_of_injective _ (fun a b h => by linarith [h])]
    exact Finset.le_sup_of_le hmem (by simp [Nat.add_comm])
  · refine Finset.sup_le ?_
    intro p hp
    obtain ⟨hprod, hfreeA, hfreeB, hpar⟩ := Finset.mem_filter.mp hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hprod
    have hsub : p.2.image (fun y => 2 * y + 1) ⊆ B.image (fun y => 2 * y + 1) :=
      Finset.image_subset_image (Finset.mem_powerset.mp hB)
    have hfreeS : ThreeAPFree (((p.2.image (fun y => 2 * y + 1) : Finset ℤ) : Set ℤ)) := by
      refine (ThreeAPFree_image_iff (φ := fun y : ℤ => 2 * y + 1) (fun a b h => by linarith [h]) ?_).mpr hfreeB
      · intro x y z
        constructor <;> intro h <;> nlinarith [h]
    have hmemS : p.2.image (fun y => 2 * y + 1) ∈
        (B.image (fun y => 2 * y + 1)).powerset.filter (fun S : Finset ℤ => ThreeAPFree ((S : Finset ℤ) : Set ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfreeS⟩
    have hle : p.1.card ≤ reduced A (p.2.image (fun y => 2 * y + 1)) :=
      le_reduced (Finset.mem_powerset.mp hA) hfreeA ((avoids_parity_iff p.1 p.2).mpr hpar)
    refine Finset.le_sup_of_le hmemS ?_
    rw [Finset.card_image_of_injective _ (fun a b h => by linarith [h])]
    omega

/-- **A two-sided parity set is subadditive**: `f(2A ∪ (2B + 1)) ≤ f(A) + f(B)`; the
inequality can be strict (`twoSided_not_direct_sum`). -/
theorem maxAPFreeCard_twoSided_le (A B : Finset ℤ) :
    ((A.image (fun x => 2 * x)) ∪ (B.image (fun y => 2 * y + 1))).maxAPFreeCard 3 ≤
      A.maxAPFreeCard 3 + B.maxAPFreeCard 3 := by
  classical
  rw [maxAPFreeCard_twoSided]
  refine Finset.sup_le ?_
  intro p hp
  obtain ⟨hprod, hfreeA, hfreeB, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hA, hB⟩ := Finset.mem_product.mp hprod
  exact Nat.add_le_add
    (card_le_maxAPFreeCard (Finset.mem_powerset.mp hA) ((isAPOfLengthFree_three_iff _).mpr hfreeA))
    (card_le_maxAPFreeCard (Finset.mem_powerset.mp hB) ((isAPOfLengthFree_three_iff _).mpr hfreeB))

/-- **The inequality can be strict.** For `A = B = {0, 1}`, `2A ∪ (2B + 1) = {0, 1, 2, 3}` has
level `3`, below `f(A) + f(B) = 4`: `{0, 1}` is not an admissible pair of residues modulo `2`
(`not_admissible_zero_one_thm`). -/
theorem twoSided_not_direct_sum :
    (((({0, 1} : Finset ℤ)).image (fun x => 2 * x)) ∪
      (({0, 1} : Finset ℤ)).image (fun y => 2 * y + 1)).maxAPFreeCard 3 = 3 ∧
    (({0, 1} : Finset ℤ)).maxAPFreeCard 3 = 2 := by
  have hmem : ∀ x ∈ ({0, 1, 2, 3} : Finset ℤ), x ∈ [0, 1, 2, 3] := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hU : (((({0, 1} : Finset ℤ)).image (fun x => 2 * x)) ∪
      (({0, 1} : Finset ℤ)).image (fun y => 2 * y + 1)) = ({0, 1, 2, 3} : Finset ℤ) := by
    decide
  constructor
  · rw [hU]
    refine le_antisymm ?_ ?_
    · have := Search.maxAPFreeCard_lt (A := ({0, 1, 2, 3} : Finset ℤ)) (k := 4) hmem (by decide)
      omega
    · simpa using card_le_maxAPFreeCard (s := ({0, 1, 2, 3} : Finset ℤ)) (t := {0, 1, 3})
        (by decide) ((isAPOfLengthFree_three_iff _).mpr (by decide))
  · exact maxAPFreeCard_of_card_le_two (by simp)

end Erdos201

end
