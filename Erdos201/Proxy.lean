module

public import Erdos201.Pinned
public import Erdos201.Uniform
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Cast.Field
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hosts in characteristic zero: integer proxies

A *host* is a finite set of integers and its level is `maxAPFreeCard k`, the largest size of a
subset without a `k`-term arithmetic progression. Riddell (1969) states the function `G_k(N)` for
sets of real numbers, and `google-deepmind/formal-conjectures` states it for sets of integers.
This module proves that the two readings coincide, and more generally that the ambient vector
space over `ℚ` does not matter:

* `int_proxy`: every finite set `s` of a vector space over `ℚ` (so of `ℚ`, `ℝ`, `ℂ`, `ℚ^n`, …) has
  an *integer proxy*: a set `t` of integers with `t.card = s.card` and
  `t.maxAPFreeCard k = s.maxAPFreeCard k` for **every** `k` at once;

The proof writes the points of `s` in coordinates with respect to a basis over `ℚ`, scales the
coordinates to integers by a common multiple `D` of the denominators (bounded by `C` in absolute
value), and combines the `d` coordinates of a point into one integer, most significant digit
first, in the base `B = 3 * (|s| + 1) * C + 1` (the coefficients `1`, `i - 1` and `-i` of a relation
with `|i| ≤ |s|` are at most `|s| + 1` in absolute value, so each coordinate of such a combination
of three points is below `B` in absolute value). A balanced digit string below the base is unique,
so the
map `y` reflects and preserves every relation `u - u₀ - i • (u₁ - u₀) = 0` with `|i| ≤ |s|`
among points of `s` (`exists_relation_proxy`); and a map with that property carries progressions
to progressions and back (`IsAPParam_image_iff_of_injOn`), so the levels agree
(`maxAPFreeCard_image_eq`).

The consequences for Erdős Problem #201 are `G_le_maxAPFreeCard` (the integer guarantee `G k N`
is the guarantee for every finite set of reals, or of any vector space over `ℚ`), `Gr_eq_G`
(Riddell's real-valued function equals `Erdos201.G`), and `uniform_real` (the uniform bound of
version 0.2.0 holds for sets of reals). Along the way, `maxAPFreeCard_image_of_injective_addMonoidHom`
records that an injective homomorphism of abelian groups never changes a level.
-/

@[expose] public section

namespace Erdos201
open Finset

/-! ### Balanced digit strings -/

section Digits
variable {B : ℕ}

/-- An integer below `B` in absolute value that `B` divides is zero. -/
theorem eq_zero_of_dvd_of_natAbs_lt {z : ℤ} (hdvd : (B : ℤ) ∣ z) (hlt : z.natAbs < B) : z = 0 := by
  have h : B ∣ z.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using h1
  have h0 : z.natAbs % B = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mod_eq_of_lt hlt] at h0
  exact Int.natAbs_eq_zero.mp h0

/-- **Uniqueness of a balanced digit string.** If `B > 0` and the digits `z j` are below `B` in
absolute value, then `∑ j, z j * B ^ (d - 1 - j) = 0` only when every digit vanishes. -/
theorem digits_eq_zero_of_sum_eq_zero (hB : 0 < B) :
    ∀ (d : ℕ) (z : Fin d → ℤ), (∀ j, (z j).natAbs < B) →
      ∑ j, z j * (B : ℤ) ^ (d - 1 - (j : ℕ)) = 0 → ∀ j, z j = 0 := by
  intro d
  induction d with
  | zero => intro z _ _ j; exact j.elim0
  | succ d ih =>
    intro z hz h j
    have hsplit : (∑ i : Fin (d + 1), z i * (B : ℤ) ^ (d + 1 - 1 - (i : ℕ))) =
        (B : ℤ) * ∑ i : Fin d, z (i.castSucc) * (B : ℤ) ^ (d - 1 - (i : ℕ)) + z (Fin.last d) := by
      rw [Fin.sum_univ_castSucc (fun i => z i * (B : ℤ) ^ (d + 1 - 1 - (i : ℕ)))]
      have e1 : ∀ i : Fin d,
          (d + 1 - 1 - ((i.castSucc : Fin (d + 1)) : ℕ)) = d - (i : ℕ) := by
        intro i
        have hi := i.isLt
        simp only [Fin.val_castSucc]
        omega
      have e2 : (d + 1 - 1 - ((Fin.last d : Fin (d + 1)) : ℕ)) = 0 := by simp
      rw [Finset.sum_congr rfl (fun i _ => by rw [e1 i]), e2, pow_zero, mul_one,
        add_right_cancel_iff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) < d := i.isLt
      have e : d - (i : ℕ) = (d - 1 - (i : ℕ)) + 1 := by omega
      rw [e, pow_succ']
      ring
    rw [hsplit] at h
    have hlast : z (Fin.last d) = 0 := by
      refine eq_zero_of_dvd_of_natAbs_lt (B := B)
        ⟨-(∑ i : Fin d, z (i.castSucc) * (B : ℤ) ^ (d - 1 - (i : ℕ))), ?_⟩ (hz (Fin.last d))
      have h1 : (B : ℤ) * (∑ i : Fin d, z (i.castSucc) * (B : ℤ) ^ (d - 1 - (i : ℕ))) =
          -z (Fin.last d) := eq_neg_of_add_eq_zero_left h
      rw [mul_neg, h1, neg_neg]
    have hS : (∑ i : Fin d, z (i.castSucc) * (B : ℤ) ^ (d - 1 - (i : ℕ))) = 0 := by
      have hb : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
      rw [hlast] at h
      have hz0 : (B : ℤ) * (∑ i : Fin d, z (i.castSucc) * (B : ℤ) ^ (d - 1 - (i : ℕ))) = 0 := by
        linarith
      exact (mul_eq_zero.mp hz0).resolve_left hb
    exact Fin.lastCases hlast (ih (fun i => z (i.castSucc)) (fun i => hz _) hS) j

end Digits

/-! ### Two readings of a finite progression -/

section Param
variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- A finite set is a progression of length `k` in *parametrized form*: some injective list `g`
of `k` points of the set has constant step `d` from its start `a`, and the set has `k` points.
(The universe is named explicitly so that the registry's comparator sees the same declaration
in `Challenge.lean` and here.) -/
def IsAPParam.{u} {α : Type u} [AddCommMonoid α] (U : Finset α) (k : ℕ) : Prop :=
  ∃ g : Fin k → α, Function.Injective g ∧ (∀ n, g n ∈ U) ∧ U.card = k ∧
    ∃ a d : α, ∀ n, g n = a + (n : ℕ) • d

omit [DecidableEq α] in
/-- The parametrized reading holds for an injective list with constant step that fills the set. -/
theorem isAPParam_of_param (U : Finset α) (k : ℕ) (a d : α)
    (hinj : Function.Injective (fun n : Fin k => a + (n : ℕ) • d))
    (hmem : ∀ n : Fin k, a + (n : ℕ) • d ∈ U) (hcard' : U.card = k) : IsAPParam U k :=
  ⟨fun n => a + (n : ℕ) • d, hinj, hmem, hcard', a, d, fun _ => rfl⟩

omit [DecidableEq α] in
theorem card_eq_of_isAPOfLengthWith {U : Finset α} {k : ℕ} {a d : α}
    (h : ((U : Set α)).IsAPOfLengthWith k a d) : U.card = k := by
  have hc : ENat.card ((U : Set α)) = ((k : ℕ) : ℕ∞) := h.1
  rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard] at hc
  exact_mod_cast hc

/-- **The upstream reading and the parametrized reading agree.** `Set.IsAPOfLength k` on a finite
set `U` holds exactly when `U.IsAPParam k`. -/
theorem isAPOfLength_iff_isAPParam_thm (U : Finset α) (k : ℕ) :
    ((U : Set α)).IsAPOfLength k ↔ IsAPParam U k := by
  constructor
  · rintro ⟨a, d, hcard, heq⟩
    have hset : ∀ x : α, (x ∈ {a + (n : ℕ) • d | (n : ℕ) (_ : n < ((k : ℕ) : ℕ∞))}) ↔
        (∃ n : ℕ, n < k ∧ a + (n : ℕ) • d = x) := by
      intro x
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, ENat.natCast_lt_natCast.mp hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨n, ENat.natCast_lt_natCast.mpr hn, rfl⟩
    have himg : U = Finset.univ.image (fun n : Fin k => a + (n : ℕ) • d) := by
      ext x
      have hx : (x ∈ U) ↔ (∃ n : ℕ, n < k ∧ a + (n : ℕ) • d = x) := by
        rw [← Finset.mem_coe, heq]
        exact hset x
      rw [hx]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, hn⟩, by simp⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(n : ℕ), n.isLt, by simp⟩
    have hcard' : U.card = k := card_eq_of_isAPOfLengthWith ⟨hcard, heq⟩
    have hinj' : Set.InjOn (fun n : Fin k => a + (n : ℕ) • d) ↑(Finset.univ : Finset (Fin k)) := by
      refine (Finset.card_image_iff).mp ?_
      rw [← himg, hcard', Finset.card_univ, Fintype.card_fin]
    have hinj : Function.Injective (fun n : Fin k => a + (n : ℕ) • d) := fun m n h =>
      hinj' (Finset.mem_coe.mpr (Finset.mem_univ m)) (Finset.mem_coe.mpr (Finset.mem_univ n)) h
    have hmem : ∀ n : Fin k, a + (n : ℕ) • d ∈ U := by
      intro n; rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ n)
    exact isAPParam_of_param U k a d hinj hmem hcard'
  · rintro ⟨g, hgi, hgU, hcard, a, d, hgd⟩
    by_cases hk : k = 0
    · subst hk
      have hU : U = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨a, d, ?_, ?_⟩
      · rw [hU]; simp
      · rw [hU]; ext x; simp
    have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hcard
    · have himg : Finset.univ.image g = U := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx; exact hgU n
        · rw [Finset.card_image_of_injective _ hgi, Finset.card_univ, Fintype.card_fin, ← hcard]
      ext x
      have hset : ∀ x : α, (x ∈ {a + (n : ℕ) • d | (n : ℕ) (_ : n < ((k : ℕ) : ℕ∞))}) ↔
          (∃ n : ℕ, n < k ∧ a + (n : ℕ) • d = x) := by
        intro x
        constructor
        · rintro ⟨n, hn, rfl⟩
          exact ⟨n, ENat.natCast_lt_natCast.mp hn, rfl⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨n, ENat.natCast_lt_natCast.mpr hn, rfl⟩
      rw [hset x]
      constructor
      · intro hxU
        obtain ⟨n, _, hnx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (himg ▸ Finset.mem_coe.mpr hxU))
        exact ⟨(n : ℕ), n.isLt, (hgd n).symm.trans hnx⟩
      · rintro ⟨n, hn, hnx⟩
        have hx : x = g ⟨n, hn⟩ := by
          rw [← hnx]
          exact (hgd ⟨n, hn⟩).symm
        rw [hx]
        exact Finset.mem_coe.mpr (hgU _)

end Param

/-! ### Transfer along a map that preserves the step relation -/

section Transfer
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [DecidableEq V] [DecidableEq W]

theorem eq_add_of_sub_eq_zero {G : Type*} [AddCommGroup G] {x x₀ x₁ : G} {n : ℕ}
    (h : x - x₀ - (n : ℤ) • (x₁ - x₀) = 0) : x = x₀ + (n : ℕ) • (x₁ - x₀) := by
  have h' := sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)
  rw [natCast_zsmul] at h'
  exact h'.trans (add_comm _ _)

theorem sub_eq_zero_of_eq_add {G : Type*} [AddCommGroup G] {x x₀ x₁ : G} {n : ℕ}
    (h : x = x₀ + (n : ℕ) • (x₁ - x₀)) : x - x₀ - (n : ℤ) • (x₁ - x₀) = 0 := by
  rw [h, natCast_zsmul, add_sub_cancel_left, sub_self]

omit [DecidableEq V] in
/-- **Progressions transfer along a map that is injective on `U` and reflects the step relation
on triples of `U`.** -/
theorem IsAPParam_image_iff_of_injOn {y : V → W} {U : Finset V} (hy : Set.InjOn y U)
    (hrel : ∀ u₀ ∈ U, ∀ u₁ ∈ U, ∀ u ∈ U, ∀ n : ℕ, n < U.card →
      (u - u₀ - (n : ℤ) • (u₁ - u₀) = 0 ↔ y u - y u₀ - (n : ℤ) • (y u₁ - y u₀) = 0))
    (k : ℕ) : IsAPParam (U.image y) k ↔ IsAPParam U k := by
  have hcardU : (U.image y).card = U.card := Finset.card_image_iff.mpr hy
  constructor
  · rintro ⟨g', hgi, hgU, hcard, a', d', hgd⟩
    have hUk : U.card = k := by rw [← hcardU, hcard]
    have pick : ∀ n : Fin k, ∃ x ∈ U, y x = g' n := by
      intro n
      obtain ⟨x, hx, hxg⟩ := Finset.mem_image.mp (hgU n)
      exact ⟨x, hx, hxg⟩
    choose g hgU hgy using pick
    by_cases hk : 0 < k
    · by_cases hk1 : 1 < k
      · have hstep : ∀ n : Fin k, g n = g ⟨0, hk⟩ + (n : ℕ) • (g ⟨1, hk1⟩ - g ⟨0, hk⟩) := by
          intro n
          apply eq_add_of_sub_eq_zero
          refine (hrel _ (hgU ⟨0, hk⟩) _ (hgU ⟨1, hk1⟩) _ (hgU n) (n : ℕ) ?_).mpr ?_
          · rw [hUk]; exact n.isLt
          · rw [hgy n, hgy ⟨0, hk⟩, hgy ⟨1, hk1⟩]
            have h0 : g' ⟨0, hk⟩ = a' := by rw [hgd ⟨0, hk⟩]; simp
            have h1 : g' ⟨1, hk1⟩ = a' + d' := by rw [hgd ⟨1, hk1⟩]; simp
            rw [h0, h1, hgd n]
            simp [natCast_zsmul]
        refine ⟨g, ?_, hgU, hUk, g ⟨0, hk⟩, g ⟨1, hk1⟩ - g ⟨0, hk⟩, hstep⟩
        intro m n hmn
        exact hgi (by rw [← hgy m, ← hgy n]; exact congrArg y hmn)
      · -- k = 1
        have hk1' : k = 1 := by omega
        subst hk1'
        refine ⟨g, fun m n hmn => hgi (by rw [← hgy m, ← hgy n]; exact congrArg y hmn), hgU, hUk,
          g ⟨0, hk⟩, 0, fun n => ?_⟩
        · have : n = ⟨0, hk⟩ := Fin.ext (by have := n.isLt; omega)
          subst this
          simp
    · -- k = 0
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨g, fun n => n.elim0, fun n => n.elim0, hUk, 0, 0, fun n => n.elim0⟩
  · rintro ⟨g, hgi, hgU, hcard, a, d, hgd⟩
    by_cases hk : 0 < k
    · by_cases hk1 : 1 < k
      · refine ⟨fun n => y (g n), fun m n h => hgi (hy (hgU m) (hgU n) h),
          fun n => Finset.mem_image_of_mem _ (hgU n), hcardU.trans hcard, y (g ⟨0, hk⟩),
          y (g ⟨1, hk1⟩) - y (g ⟨0, hk⟩), fun n => ?_⟩
        apply eq_add_of_sub_eq_zero
        refine (hrel _ (hgU ⟨0, hk⟩) _ (hgU ⟨1, hk1⟩) _ (hgU n) (n : ℕ) ?_).mp ?_
        · rw [hcard]; exact n.isLt
        · exact sub_eq_zero_of_eq_add (by simp [hgd n, hgd ⟨0, hk⟩, hgd ⟨1, hk1⟩])
      · have hk1' : k = 1 := by omega
        subst hk1'
        exact ⟨fun n => y (g n), fun m n h => hgi (hy (hgU m) (hgU n) h),
          fun n => Finset.mem_image_of_mem _ (hgU n), hcardU.trans hcard, y (g ⟨0, hk⟩), 0,
          fun n => by have : n = ⟨0, hk⟩ := Fin.ext (by have := n.isLt; omega); subst this; simp⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨fun n => n.elim0, fun n => n.elim0, fun n => n.elim0, hcardU.trans hcard, 0, 0,
        fun n => n.elim0⟩

omit [AddCommGroup W] in
/-- A subset of the image of an injective-on-`U` map is the image of a subset of `U`. -/
theorem exists_subset_image_eq {y : V → W} {U : Finset V} (hy : Set.InjOn y U) {T : Finset W}
    (hT : T ⊆ U.image y) :
    ∃ U₀ : Finset V, U₀ ⊆ U ∧ U₀.image y = T ∧ Set.InjOn y U₀ := by
  have pickT : ∀ z : W, z ∈ T → ∃ x ∈ U, y x = z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT hz)
    exact ⟨x, hx, rfl⟩
  have pick : ∀ z : W, ∃ x : V, z ∈ T → (x ∈ U ∧ y x = z) := by
    intro z
    by_cases hz : z ∈ T
    · obtain ⟨x, hx, hxy⟩ := pickT z hz
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
    · exact ⟨Classical.arbitrary V, fun h => absurd h hz⟩
  choose x hx hxy using pick
  have hsub : T.image x ⊆ U := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact hx z hz
  have himg : (T.image x).image y = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, h⟩ := Finset.mem_image.mp hz
      obtain ⟨z', hz', hza⟩ := Finset.mem_image.mp ha
      have hzz : z' = z := (hxy z' hz').symm.trans (hza ▸ h)
      rw [← hzz]
      exact hz'
    · intro hz
      exact Finset.mem_image.mpr ⟨x z, Finset.mem_image_of_mem _ hz, hxy z hz⟩
  have hinj : Set.InjOn y (T.image x) := by
    intro p hp q hq h
    obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, hpb⟩ := Finset.mem_image.mp hq
    rw [← hpa, ← hpb] at h ⊢
    exact hy (hx a ha) (hx b hb) h
  exact ⟨T.image x, hsub, himg, hinj⟩

/-- **The level does not change along an injective-on-`s` map that reflects the step relation.** -/
theorem maxAPFreeCard_image_eq {y : V → W} {s : Finset V} (hy : Set.InjOn y s)
    (hrel : ∀ u₀ ∈ s, ∀ u₁ ∈ s, ∀ u ∈ s, ∀ n : ℕ, n < s.card →
      (u - u₀ - (n : ℤ) • (u₁ - u₀) = 0 ↔ y u - y u₀ - (n : ℤ) • (y u₁ - y u₀) = 0))
    (k : ℕ) : (s.image y).maxAPFreeCard k = s.maxAPFreeCard k := by
  classical
  -- on subsets of `s`, progressions of every length go back and forth along `y`
  have hparam : ∀ U : Finset V, U ⊆ s →
      (((U.image y : Finset W) : Set W).IsAPOfLength k ↔ ((U : Set V)).IsAPOfLength k) := by
    intro U hU
    rw [isAPOfLength_iff_isAPParam_thm, isAPOfLength_iff_isAPParam_thm]
    exact IsAPParam_image_iff_of_injOn (hy.mono hU)
      (fun u₀ hu₀ u₁ hu₁ u hu n hn =>
        hrel u₀ (hU hu₀) u₁ (hU hu₁) u (hU hu) n (lt_of_lt_of_le hn (Finset.card_le_card hU))) k
  -- the image of a free subset is free
  have key1 : ∀ U ∈ s.powerset.filter (fun U : Finset V => ((U : Set V)).IsAPOfLengthFree k),
      ∃ X ∈ (s.image y).powerset.filter (fun X : Finset W => ((X : Set W)).IsAPOfLengthFree k),
        X = U.image y ∧ X.card = U.card := by
    intro U hU
    obtain ⟨hUps, hUfree⟩ := Finset.mem_filter.mp hU
    have hUs : U ⊆ s := Finset.mem_powerset.mp hUps
    have hWfree : ((U.image y : Finset W) : Set W).IsAPOfLengthFree k := by
      intro T hT hTAP
      have hTfin : T.Finite := (Finset.finite_toSet (U.image y)).subset hT
      obtain ⟨T₀, hT₀⟩ := hTfin.exists_finset
      have hT₀c : ((T₀ : Finset W) : Set W) = T := Set.ext fun z => hT₀ z
      have hT₀sub : T₀ ⊆ U.image y := fun z hz => hT (hT₀c ▸ Finset.mem_coe.mpr hz)
      have hT₀AP : (((T₀ : Finset W) : Set W)).IsAPOfLength k := hT₀c ▸ hTAP
      obtain ⟨U₀, hU₀U, hU₀T, hU₀inj⟩ := exists_subset_image_eq (hy.mono hUs) hT₀sub
      have hU₀AP : (((U₀ : Finset V) : Set V)).IsAPOfLength k :=
        (hparam U₀ (hU₀U.trans hUs)).mp (by rw [hU₀T]; exact hT₀AP)
      exact hUfree ((U₀ : Finset V) : Set V) (Finset.coe_subset.mpr hU₀U) hU₀AP
    exact ⟨U.image y, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.image_subset_image hUs), hWfree⟩, rfl,
      Finset.card_image_iff.mpr (hy.mono hUs)⟩
  -- a free subset of the image is the image of a free subset
  have key2 : ∀ X ∈ (s.image y).powerset.filter (fun X : Finset W => ((X : Set W)).IsAPOfLengthFree k),
      ∃ U ∈ s.powerset.filter (fun U : Finset V => ((U : Set V)).IsAPOfLengthFree k),
        U.image y = X ∧ U.card = X.card := by
    intro X hX
    obtain ⟨hXps, hXfree⟩ := Finset.mem_filter.mp hX
    obtain ⟨U, hUs, hUX, hUinj⟩ := exists_subset_image_eq hy (Finset.mem_powerset.mp hXps)
    have hUfree : ((U : Set V)).IsAPOfLengthFree k := by
      intro T hT hTAP
      have hTfin : T.Finite := (Finset.finite_toSet U).subset hT
      obtain ⟨T₀, hT₀⟩ := hTfin.exists_finset
      have hT₀c : ((T₀ : Finset V) : Set V) = T := Set.ext fun z => hT₀ z
      have hT₀sub : T₀ ⊆ U := fun z hz => hT (hT₀c ▸ Finset.mem_coe.mpr hz)
      have hT₀AP : (((T₀ : Finset V) : Set V)).IsAPOfLength k := hT₀c ▸ hTAP
      have himgAP : (((T₀.image y : Finset W) : Set W)).IsAPOfLength k :=
        (hparam T₀ (hT₀sub.trans hUs)).mpr hT₀AP
      have hsub : ((T₀.image y : Finset W) : Set W) ⊆ ((X : Finset W) : Set W) :=
        Finset.coe_subset.mpr (by rw [← hUX]; exact Finset.image_subset_image hT₀sub)
      exact hXfree ((T₀.image y : Finset W) : Set W) hsub himgAP
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUs, hUfree⟩, hUX,
      hUX ▸ (Finset.card_image_iff.mpr hUinj).symm⟩
  unfold Finset.maxAPFreeCard
  refine le_antisymm (Finset.sup_le fun X hX => ?_) (Finset.sup_le fun U hU => ?_)
  · obtain ⟨U, hU, rfl, hcard⟩ := key2 X hX
    rw [← hcard]
    exact Finset.le_sup hU
  · obtain ⟨X, hX, rfl, hcard⟩ := key1 U hU
    rw [← hcard]
    exact Finset.le_sup hX

omit [DecidableEq V] [DecidableEq W] in
/-- **An injective homomorphism of abelian groups never changes a level**: for every `k`,
`maxAPFreeCard k` of the image of `s` under `f` is that of `s`. -/
theorem maxAPFreeCard_image_of_injective_addMonoidHom_thm (f : V →+ W) (hf : Function.Injective f)
    (s : Finset V) (k : ℕ) :
    (s.map (⟨f, hf⟩ : V ↪ W)).maxAPFreeCard k = s.maxAPFreeCard k := by
  classical
  have h : s.map (⟨f, hf⟩ : V ↪ W) = s.image f := Finset.map_eq_image _ _
  rw [h]
  refine maxAPFreeCard_image_eq (y := f) (fun x hx x' hx' h => hf h) ?_ k
  intro u₀ _ u₁ _ u _ n _
  have e : f u - f u₀ - (n : ℤ) • (f u₁ - f u₀) = f (u - u₀ - (n : ℤ) • (u₁ - u₀)) := by
    rw [map_sub, map_zsmul, map_sub, map_sub]
  constructor
  · intro h
    rw [e, h, map_zero]
  · intro h
    rw [e, ← map_zero f] at h
    exact hf h

end Transfer

/-! ### Integer proxies in characteristic zero -/

section Proxy
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **Clearing a denominator.** When the denominator of the rational `q` divides the natural
number `D`, the integer `D / q.den * q.num` is `D * q`. -/
theorem cast_div_den_mul_num {q : ℚ} {D : ℕ} (hdvd : ((q.den : ℕ) : ℤ) ∣ ((D : ℕ) : ℤ)) :
    (((((D : ℕ) : ℤ) / ((q.den : ℕ) : ℤ)) * (q.num : ℤ) : ℤ) : ℚ) = (D : ℕ) * q := by
  have hk : (((D : ℕ) : ℤ) / ((q.den : ℕ) : ℤ)) * ((q.den : ℕ) : ℤ) = ((D : ℕ) : ℤ) :=
    Int.ediv_mul_cancel hdvd
  have hd : ((((D : ℕ) : ℤ) / ((q.den : ℕ) : ℤ) : ℤ) : ℚ) * ((((q.den : ℕ) : ℤ)) : ℚ) =
      (((D : ℕ) : ℤ) : ℚ) := by
    rw [← Int.cast_mul, hk]
  have hnum : ((q.num : ℤ) : ℚ) = q * ((q.den : ℕ) : ℚ) := (Rat.mul_den_eq_num q).symm
  have hdcast : ((((q.den : ℕ) : ℤ)) : ℚ) = ((q.den : ℕ) : ℚ) := Int.cast_natCast _
  have hDcast : (((D : ℕ) : ℤ) : ℚ) = (D : ℕ) := Int.cast_natCast _
  rw [Int.cast_mul, hnum, ← hdcast, ← hDcast]
  linear_combination q * hd

/-- **Relation proxies in characteristic zero.** For every finite set `s` of a vector space over
`ℚ` there is a map `y : V → ℤ` that, on triples of points of `s`, reflects and preserves every
relation `u - u₀ - i • (u₁ - u₀) = 0` with `|i| ≤ |s|`. -/
theorem exists_relation_proxy (s : Finset V) :
    ∃ y : V → ℤ, ∀ u₀ ∈ s, ∀ u₁ ∈ s, ∀ u ∈ s, ∀ i : ℤ, i.natAbs ≤ s.card →
      (u - u₀ - i • (u₁ - u₀) = 0 ↔ y u - y u₀ - i * (y u₁ - y u₀) = 0) := by
  classical
  set Bb : Module.Basis (Module.Free.ChooseBasisIndex ℚ V) ℚ V := Module.Free.chooseBasis ℚ V with
    hBb
  set T : Finset (Module.Free.ChooseBasisIndex ℚ V) :=
    s.biUnion (fun x => (Bb.repr x).support) with hT
  set D : ℕ := ∏ x ∈ s, ∏ t ∈ T, (Bb.repr x t).den with hD
  set zx : V → Module.Free.ChooseBasisIndex ℚ V → ℤ :=
    fun x t => ((D : ℤ) / ((Bb.repr x t).den : ℤ)) * (Bb.repr x t).num with hzx
  set C : ℕ := s.sup (fun x => T.sup (fun t => (zx x t).natAbs)) with hC
  set K : ℕ := s.card + 1 with hK
  set B : ℕ := 3 * K * C + 1 with hB
  set d := T.card with hd
  set e : {x // x ∈ T} ≃ Fin d := T.equivFin with he
  set y : V → ℤ :=
    fun x => ∑ j : Fin d, zx x (e.symm j) * (B : ℤ) ^ (d - 1 - (j : ℕ)) with hy
  have hDpos : 0 < D := Finset.prod_pos fun x _ => Finset.prod_pos fun t _ => (Bb.repr x t).den_pos
  have hBpos : 0 < B := by rw [hB]; omega
  have hden_dvd : ∀ x ∈ s, ∀ t ∈ T, ((Bb.repr x t).den : ℕ) ∣ D := by
    intro x hx t ht
    exact dvd_trans (Finset.dvd_prod_of_mem (fun t => (Bb.repr x t).den) ht)
      (Finset.dvd_prod_of_mem (fun x => ∏ t ∈ T, (Bb.repr x t).den) hx)
  have hzx_cast : ∀ x ∈ s, ∀ t ∈ T, ((zx x t : ℤ) : ℚ) = (D : ℚ) * (Bb.repr x t) := by
    intro x hx t ht
    have hdvd : ((Bb.repr x t).den : ℤ) ∣ ((D : ℕ) : ℤ) := by exact_mod_cast hden_dvd x hx t ht
    rw [hzx]
    exact cast_div_den_mul_num hdvd
  have hb : ∀ x ∈ s, ∀ t ∈ T, (zx x t).natAbs ≤ C := by
    intro x hx t ht
    have h1 : T.sup (fun t => (zx x t).natAbs) ≤ s.sup (fun x => T.sup (fun t => (zx x t).natAbs)) :=
      Finset.le_sup (f := fun x => T.sup (fun t => (zx x t).natAbs)) hx
    have h2 : (zx x t).natAbs ≤ T.sup (fun t => (zx x t).natAbs) :=
      Finset.le_sup (f := fun t => (zx x t).natAbs) ht
    exact h2.trans h1
  have hzero : ∀ x ∈ s, ∀ t ∉ T, Bb.repr x t = 0 := by
    intro x hx t ht
    exact Finsupp.notMem_support_iff.mp
      (fun hmem => ht (Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩))
  have hzx0 : ∀ x ∈ s, ∀ t ∉ T, zx x t = 0 := by
    intro x hx t ht
    simp [hzx, hzero x hx t ht]
  -- the transfer for a combination of at most three points with coefficients below K
  have core : ∀ (m : ℕ) (hm : m ≤ 3) (p : Fin m → V) (hpS : ∀ n, p n ∈ s) (c : Fin m → ℤ)
      (hcK : ∀ n, (c n).natAbs ≤ K),
      ((∑ n, c n • p n) = 0 ↔
        (∑ n, c n * (∑ j : Fin d, zx (p n) (e.symm j) * (B : ℤ) ^ (d - 1 - (j : ℕ)))) = 0) := by
    intro m hm p hpS c hcK
    set w : Module.Free.ChooseBasisIndex ℚ V → ℤ := fun t => ∑ n, c n * zx (p n) t with hw
    -- the integer combination is the digit string of `w`
    have hsum : (∑ n, c n * (∑ j : Fin d, zx (p n) (e.symm j) * (B : ℤ) ^ (d - 1 - (j : ℕ)))) =
        ∑ j : Fin d, w (e.symm j) * (B : ℤ) ^ (d - 1 - (j : ℕ)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hw0_of_notMem : ∀ t ∉ T, w t = 0 := by
      intro t ht
      show (∑ n, c n * zx (p n) t) = 0
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [hzx0 (p n) (hpS n) t ht, mul_zero]
    -- every digit is below the base
    have hwb : ∀ t, (w t).natAbs < B := by
      intro t
      by_cases ht : t ∈ T
      · have h1 : |w t| ≤ ∑ n, |c n * zx (p n) t| :=
          Finset.abs_sum_le_sum_abs (fun n : Fin m => c n * zx (p n) t) Finset.univ
        rw [Int.abs_eq_natAbs] at h1
        have h2 : (∑ n, (|c n * zx (p n) t| : ℤ)) ≤ ((m * (K * C) : ℕ) : ℤ) := by
          calc
            (∑ n, (|c n * zx (p n) t| : ℤ)) =
                ∑ n, (((c n).natAbs * (zx (p n) t).natAbs : ℕ) : ℤ) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
              exact_mod_cast rfl
            _ ≤ ∑ n, ((K * C : ℕ) : ℤ) := by
              exact_mod_cast Finset.sum_le_sum fun n _ =>
                Nat.mul_le_mul (hcK n) (hb (p n) (hpS n) t ht)
            _ = ((m * (K * C) : ℕ) : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
              push_cast
              ring
        have hmcast : ((m * (K * C) : ℕ) : ℤ) ≤ ((3 * K * C : ℕ) : ℤ) := by
          have hle : m * (K * C) ≤ 3 * (K * C) := Nat.mul_le_mul_right _ hm
          have heq : 3 * (K * C) = 3 * K * C := by ring
          exact_mod_cast hle.trans_eq heq
        have hle : ((w t).natAbs : ℤ) ≤ ((3 * K * C : ℕ) : ℤ) := h1.trans (h2.trans hmcast)
        have hlt : ((w t).natAbs : ℤ) < ((B : ℕ) : ℤ) := by rw [hB]; omega
        exact_mod_cast hlt
      · rw [hw0_of_notMem t ht, Int.natAbs_zero]
        rw [hB]
        omega
    -- the rational coordinates of the combination
    have hrepr0 : ∀ (hV : (∑ n, c n • p n) = 0) (t : Module.Free.ChooseBasisIndex ℚ V),
        (∑ n, c n * (Bb.repr (p n) t)) = 0 := by
      intro hV t
      have h0 : Bb.repr (∑ n, c n • p n) = 0 := by rw [hV, map_zero]
      rw [map_sum] at h0
      simp only [map_zsmul] at h0
      have h1 := congrArg (fun F : Module.Free.ChooseBasisIndex ℚ V →₀ ℚ => F t) h0
      simpa [Finsupp.sum_apply] using h1
    have hwq : ∀ t, ((w t : ℤ) : ℚ) = (D : ℚ) * (∑ n, c n * (Bb.repr (p n) t)) := by
      intro t
      by_cases ht : t ∈ T
      · show ((∑ n, c n * zx (p n) t : ℤ) : ℚ) = (D : ℚ) * (∑ n, c n * (Bb.repr (p n) t))
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Int.cast_mul, hzx_cast (p n) (hpS n) t ht]
        ring
      · rw [hw0_of_notMem t ht, Int.cast_zero,
          Finset.sum_eq_zero fun n _ => by rw [hzero (p n) (hpS n) t ht]; simp, mul_zero]
    constructor
    · intro hV
      rw [hsum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : ((w (e.symm j) : ℤ) : ℚ) = 0 := by
        rw [hwq, hrepr0 hV, mul_zero]
      have hz0 : w (e.symm j) = 0 := by exact_mod_cast hz
      rw [hz0, zero_mul]
    · intro hZ
      have hdig : ∀ j : Fin d, w (e.symm j) = 0 :=
        digits_eq_zero_of_sum_eq_zero (B := B) hBpos d _ (fun j => hwb _)
          (by rw [← hsum]; exact hZ)
      have hw0 : ∀ t, w t = 0 := by
        intro t
        by_cases ht : t ∈ T
        · have hz : w (e.symm (e ⟨t, ht⟩)) = 0 := hdig (e ⟨t, ht⟩)
          simpa using hz
        · exact hw0_of_notMem t ht
      have hrepr : ∀ t, (∑ n, c n * (Bb.repr (p n) t)) = 0 := by
        intro t
        have h1 : (D : ℚ) * (∑ n, c n * (Bb.repr (p n) t)) = 0 := by
          rw [← hwq t, hw0 t, Int.cast_zero]
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (by exact_mod_cast hDpos.ne')
        · exact h
      refine (Bb.repr.map_eq_zero_iff).mp ?_
      rw [map_sum]
      simp only [map_zsmul]
      refine Finsupp.ext fun t => ?_
      simpa [Finsupp.sum_apply] using hrepr t
  refine ⟨y, ?_⟩
  intro u₀ hu₀ u₁ hu₁ u hu i hi
  set pvec : Fin 3 → V := fun n => if n = 0 then u else if n = 1 then u₀ else u₁ with hpv
  set cvec : Fin 3 → ℤ := fun n => if n = 0 then 1 else if n = 1 then i - 1 else -i with hcv
  have hpS : ∀ n : Fin 3, pvec n ∈ s := by
    intro n
    by_cases h0 : n = 0
    · simp [hpv, h0]
      exact hu
    · by_cases h1 : n = 1
      · simp [hpv, h1]
        exact hu₀
      · have h2 : n = 2 := by
          refine Fin.ext ?_
          have hn := n.isLt
          have hn0 : (n : ℕ) ≠ 0 := fun hc => h0 (Fin.ext hc)
          have hn1 : (n : ℕ) ≠ 1 := fun hc => h1 (Fin.ext hc)
          omega
        simp [hpv, h2]
        exact hu₁
  have hcK : ∀ n : Fin 3, (cvec n).natAbs ≤ K := by
    intro n
    by_cases h0 : n = 0
    · simp [hcv, h0, hK]
    · by_cases h1 : n = 1
      · have hle : (i - 1).natAbs ≤ K := by
          have h1' := Int.natAbs_sub_le i 1
          rw [Int.natAbs_one] at h1'
          rw [hK]
          omega
        simpa [hcv, h0, h1] using hle
      · have hle : (-i).natAbs ≤ K := by
          rw [Int.natAbs_neg, hK]
          omega
        simpa [hcv, h0, h1] using hle
  have hcore := core 3 le_rfl pvec hpS cvec hcK
  have e0 : pvec 0 = u := by simp [hpv]
  have e1 : pvec 1 = u₀ := by simp [hpv]
  have e2 : pvec 2 = u₁ := by simp [hpv]
  have f0 : cvec 0 = 1 := by simp [hcv]
  have f1 : cvec 1 = i - 1 := by simp [hcv]
  have f2 : cvec 2 = -i := by simp [hcv]
  have sum3 : ∀ (f : Fin 3 → ℤ), ∑ n, f n = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  have hL : (∑ n : Fin 3, cvec n • pvec n) = u - u₀ - i • (u₁ - u₀) := by
    rw [Fin.sum_univ_three, e0, e1, e2, f0, f1, f2]
    module
  have hR : (∑ n : Fin 3, cvec n * (∑ j : Fin d, zx (pvec n) (e.symm j) * (B : ℤ) ^ (d - 1 - (j : ℕ))))
      = y u - y u₀ - i * (y u₁ - y u₀) := by
    rw [Fin.sum_univ_three, e0, e1, e2, f0, f1, f2]
    simp only [hy]
    ring
  rw [← hL, ← hR]
  exact hcore

omit [Module ℚ V] in
/-- A relation proxy is injective on its set. -/
theorem injOn_of_relation_proxy {s : Finset V} {y : V → ℤ}
    (hrel : ∀ u₀ ∈ s, ∀ u₁ ∈ s, ∀ u ∈ s, ∀ i : ℤ, i.natAbs ≤ s.card →
      (u - u₀ - i • (u₁ - u₀) = 0 ↔ y u - y u₀ - i * (y u₁ - y u₀) = 0)) : Set.InjOn y s := by
  intro x hx x' hx' h
  have hx0 := (hrel x' hx' x' hx' x hx 0 (by simp)).mpr (by simp [h])
  simp only [zero_smul, sub_zero, sub_eq_zero] at hx0
  exact hx0

/-- **Integer proxies in characteristic zero.** Every finite set `s` of a vector space over `ℚ`
(so of `ℚ`, `ℝ`, `ℂ`, `ℚ^n`, …) has an *integer proxy*: a set `t` of integers with
`t.card = s.card` and `t.maxAPFreeCard k = s.maxAPFreeCard k` for every `k` at once. -/
theorem int_proxy_thm {V : Type*} [AddCommGroup V] [Module ℚ V] (s : Finset V) :
    ∃ t : Finset ℤ, t.card = s.card ∧ ∀ k : ℕ, t.maxAPFreeCard k = s.maxAPFreeCard k := by
  classical
  obtain ⟨y, hy⟩ := exists_relation_proxy s
  have hinj : Set.InjOn y s := injOn_of_relation_proxy hy
  refine ⟨s.image y, Finset.card_image_iff.mpr hinj, fun k => ?_⟩
  exact maxAPFreeCard_image_eq hinj
    (fun u₀ hu₀ u₁ hu₁ u hu n hn => hy u₀ hu₀ u₁ hu₁ u hu n (le_of_lt hn)) k

/-- **The integer guarantee is the guarantee of every vector space over `ℚ`.** For every finite
set `s` of `N` points of reals (or of any vector space over `ℚ`), `G k N ≤ s.maxAPFreeCard k`. -/
theorem G_le_maxAPFreeCard_thm {V : Type*} [AddCommGroup V] [Module ℚ V] (k N : ℕ) (s : Finset V)
    (hs : s.card = N) : G k N ≤ s.maxAPFreeCard k := by
  obtain ⟨t, hcard, hlevel⟩ := int_proxy_thm s
  exact Nat.sInf_le ⟨t, hcard.trans hs, hlevel k⟩

/-- **The uniform bound of version 0.2.0 holds for sets of reals.** -/
theorem uniform_real_thm (N : ℕ) (s : Finset ℝ) (hs : s.card = N) :
    1242209 * R 3 N ≤ 5120000 * s.maxAPFreeCard 3 :=
  le_trans (uniform_thm N) (Nat.mul_le_mul_left _ (G_le_maxAPFreeCard_thm 3 N s hs))

/-- The embedding of the integers in a characteristic-zero ring. -/
def intCastEmbedding (R : Type*) [AddGroupWithOne R] [CharZero R] : ℤ ↪ R :=
  ⟨fun x => (x : R), fun _ _ h => Int.cast_inj.mp h⟩

/-- Riddell's function for sets of real numbers: the sharp progression-free subset-size
guarantee for arbitrary sets of `N` reals. -/
noncomputable def Gr (k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ, s.card = N ∧ s.maxAPFreeCard k = m}

theorem Gr_values_nonempty (k N : ℕ) :
    {m : ℕ | ∃ s : Finset ℝ, s.card = N ∧ s.maxAPFreeCard k = m}.Nonempty := by
  classical
  refine ⟨R k N, (Finset.Icc (1 : ℤ) N).map (intCastEmbedding ℝ), ?_, ?_⟩
  · rw [Finset.card_map]
    exact interval_card N
  · exact (maxAPFreeCard_image_of_injective_addMonoidHom_thm (Int.castRingHom ℝ).toAddMonoidHom
      (fun m n h => Int.cast_inj.mp h) _ k)

/-- **Riddell's real-valued function is `Erdos201.G`.** `Gr k N = G k N` for all `k` and `N`: the
integer statement of `google-deepmind/formal-conjectures` is the real-valued statement of the
literature. -/
theorem Gr_eq_G_thm (k N : ℕ) : Gr k N = G k N := by
  obtain ⟨t, hcard, hlevel⟩ := G_attained k N
  have h1 : Gr k N ≤ G k N := by
    unfold Gr
    refine Nat.sInf_le ⟨t.map (intCastEmbedding ℝ), ?_, ?_⟩
    · rw [Finset.card_map]
      exact hcard
    · exact (maxAPFreeCard_image_of_injective_addMonoidHom_thm (Int.castRingHom ℝ).toAddMonoidHom
        (fun m n h => Int.cast_inj.mp h) t k).trans hlevel
  obtain ⟨s, hs, hsl⟩ := Nat.sInf_mem (Gr_values_nonempty k N)
  have h2 : G k N ≤ Gr k N := by
    unfold Gr
    rw [← hsl]
    exact G_le_maxAPFreeCard_thm k N s hs
  exact le_antisymm h1 h2

end Proxy

end Erdos201

end
