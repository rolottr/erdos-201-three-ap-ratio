module

public import Erdos201.Residues
public import Mathlib.Combinatorics.Additive.Corner.Roth

/-!
# Lifts of a fixed host are beaten by the interval at finitely many sizes only

`R 3 N` is Mathlib's `rothNumberNat N` (`R_three_eq_rothNumberNat`), and Mathlib proves Roth's
theorem for it: `rothNumberNat N = o(N)` (`rothNumberNat_isLittleO_id`).

**Lifts of a fixed host have positive lag at finitely many sizes only** (Lemma 10 (2) of the
deficient-hosts notes, `docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` (version 0.1.0)). A lift of a fixed host `A` of positive level by admissible residues `T`
has `|T| * |A|` points and level `|T| * f(A)` (`Erdos201.Residues.lean`). Since `R 3 n / n → 0`,
beyond some size `n₁` every such lift has a level above the interval's:
`R 3 (|T| * |A|) < |T| * f(A)` (`lifts_eventually_above`). So no lift of `A` with `n₁` or more
points has positive lag (`lifts_eventually_not_deficient_thm`): the lifts of a fixed host are
deficient at finitely many sizes only. This is the only place where an external theorem enters,
and it is used for nothing but the existence of `n₁`.
-/

@[expose] public section

namespace Erdos201
open Finset

/-- **`R 3 N` is Mathlib's Roth number of `N`.** The interval `{1, …, N}` is the image of
`{0, …, N - 1}` under `i ↦ i + 1`, and the Roth number does not change under such a map. -/
theorem R_three_eq_rothNumberNat (N : ℕ) : R 3 N = rothNumberNat N := by
  have hIcc : (Icc (1 : ℤ) N) = (range N).image (fun i => ((i : ℕ) : ℤ) + 1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨(x - 1).toNat, ?_, ?_⟩
      · rw [Int.toNat_lt (show 0 ≤ x - 1 by omega)]
        omega
      · rw [Int.toNat_sub_of_le h.1]
        omega
    · rintro ⟨i, hi, hxi⟩
      have hiZ : ((i : ℕ) : ℤ) < ((N : ℕ) : ℤ) := by exact_mod_cast hi
      have hi' : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le i
      rw [← hxi]
      omega
  have hinj : Function.Injective (fun i : ℕ => ((i : ℕ) : ℤ) + 1) := by
    intro i j h
    have h' := Int.natCast_inj.mp h
    omega
  have hiff : ∀ x y z : ℕ,
      ((fun i : ℕ => ((i : ℕ) : ℤ) + 1) x + (fun i : ℕ => ((i : ℕ) : ℤ) + 1) z =
        (fun i : ℕ => ((i : ℕ) : ℤ) + 1) y + (fun i : ℕ => ((i : ℕ) : ℤ) + 1) y) ↔
        x + z = y + y := by
    intro x y z
    push_cast
    constructor <;> intro h <;> omega
  rw [R_three_eq, maxAPFreeCard_three, rothNumberNat_def, hIcc]
  exact addRothNumber_image hinj hiff (range N)

/-- **Roth's theorem in the form used here.** For every positive real `c` there is `n₁` with
`R 3 n ≤ c * n` for all `n ≥ n₁`. -/
theorem exists_R_three_le (c : ℝ) (hc : 0 < c) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ((R 3 n : ℕ) : ℝ) ≤ c * (n : ℝ) := by
  have hroth := rothNumberNat_isLittleO_id
  rw [Asymptotics.isLittleO_iff_forall_isBigOWith] at hroth
  have hev := (hroth hc).bound
  simp only [RCLike.norm_natCast] at hev
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n₁, fun n hn => ?_⟩
  have := hn₁ n hn
  rwa [R_three_eq_rothNumberNat n]

/-- **Lifts of a fixed host have positive lag at finitely many sizes only**
(Lemma 10 (2) of the deficient-hosts notes). For a host `A` of positive level there is `n₁` such that every lift of
`A` with `n₁` or more points has a level above the interval's: `R 3 n < |T| * f(A)` for a lift of
`n` points. -/
theorem lifts_eventually_above (A : Finset ℤ) (hA : 0 < A.maxAPFreeCard 3) :
    ∃ n₁ : ℕ, ∀ (M : ℤ) (T : Finset ℤ), 0 < M → T ⊆ Ico 0 M → Admissible M T →
      n₁ ≤ (lift M T A).card →
        R 3 ((lift M T A).card) < T.card * A.maxAPFreeCard 3 := by
  have hcard : 0 < A.card := by
    by_contra h0
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hA0
    rw [maxAPFreeCard_empty] at hA
    exact lt_irrefl _ hA
  obtain ⟨n₀, hn₀⟩ := exists_R_three_le
    ((A.maxAPFreeCard 3 : ℝ) / (2 * (A.card : ℝ))) (by positivity)
  refine ⟨max n₀ 1, fun M T hM hT hAadm hcardle => ?_⟩
  have hcardlift : (lift M T A).card = T.card * A.card := card_lift hM hT A
  rw [hcardlift] at hcardle ⊢
  have htpos : (0 : ℝ) < ((T.card * A.maxAPFreeCard 3 : ℕ) : ℝ) := by
    have h1 : 0 < T.card * A.card := by
      have : 1 ≤ T.card * A.card := (le_max_right n₀ 1).trans hcardle
      omega
    have h2 : 0 < A.maxAPFreeCard 3 := hA
    have hT0 : 0 < T.card := by
      by_contra hT0
      have hT0' : T.card = 0 := by omega
      simp [hT0'] at h1
    exact_mod_cast Nat.mul_pos hT0 h2
  have hn := hn₀ (T.card * A.card) ((le_max_left n₀ 1).trans (by simpa using hcardle))
  have hlt : ((R 3 (T.card * A.card) : ℕ) : ℝ) < ((T.card * A.maxAPFreeCard 3 : ℕ) : ℝ) := by
    calc ((R 3 (T.card * A.card) : ℕ) : ℝ)
        ≤ ((A.maxAPFreeCard 3 : ℕ) : ℝ) / (2 * (A.card : ℝ)) * ((T.card * A.card : ℕ) : ℝ) := hn
      _ = ((T.card * A.maxAPFreeCard 3 : ℕ) : ℝ) / 2 := by
          push_cast
          field_simp
      _ < ((T.card * A.maxAPFreeCard 3 : ℕ) : ℝ) := by linarith
  exact_mod_cast hlt

/-- **Lifts of a fixed host of positive level are deficient at finitely many sizes only**: beyond
some size `n₁`, no admissible lift of `A` has positive lag. -/
theorem lifts_eventually_not_deficient_thm (A : Finset ℤ) (hA : 0 < A.maxAPFreeCard 3) :
    ∃ n₁ : ℕ, ∀ (M : ℤ) (T : Finset ℤ), 0 < M → T ⊆ Ico 0 M → Admissible M T →
      n₁ ≤ (lift M T A).card → ¬ 0 < lag (lift M T A) := by
  obtain ⟨n₁, h⟩ := lifts_eventually_above A hA
  refine ⟨n₁, fun M T hM hT hAadm hcardle hpos => ?_⟩
  have h1 := h M T hM hT hAadm hcardle
  rw [card_lift hM hT A] at h1
  exact h1.asymm ((lag_lift_pos_iff_thm hM hT hAadm A).mp hpos)

end Erdos201

end
