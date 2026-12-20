/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Pinned upstream definitions for Erdős Problem #201

`Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`,
`Erdos201.R` and `Erdos201.G` are copied word for word from
`FormalConjectures/ErdosProblems/201.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` of google-deepmind/formal-conjectures
(commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`; see `NOTICE`). Only the imports are
narrowed, `public import` is used, the open conjectures of that file are left out, and in
`isAPOfLength_triple` the final `all_goals omega` is `omega`. The lemmas are the small API the
rest of the project needs: `R k N` is attained by the interval, `G k N` is attained by some set,
and `IsAPOfLengthFree 3` is Mathlib's `ThreeAPFree`.
-/

@[expose] public section

-- Definition extracts and API from google-deepmind/formal-conjectures at ecc6eb8fff91580c0a16ad135adae1d1323b2c35.
variable {α : Type*} [AddCommMonoid α]
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1
noncomputable def Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ :=
  open scoped Classical in
  (s.powerset.filter fun t : Finset α ↦ (t : Set α).IsAPOfLengthFree k).sup Finset.card
namespace Erdos201
/-- $R_k(N)$ is the largest size of a progression-free subset of $\{1,\ldots,N\}$. -/
noncomputable def R (k N : ℕ) : ℕ :=
  (Finset.Icc (1 : ℤ) N).maxAPFreeCard k

/-- $G_k(N)$ is the sharp progression-free subset-size guarantee for arbitrary
sets of $N$ integers. -/
noncomputable def G (k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m}
theorem interval_card (N : ℕ) : (Finset.Icc (1 : ℤ) N).card = N := by
  simp
theorem card_le_maxAPFreeCard {k : ℕ} {s t : Finset ℤ} (hts : t ⊆ s)
    (ht : (t : Set ℤ).IsAPOfLengthFree k) : t.card ≤ s.maxAPFreeCard k := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hts, ht⟩)
theorem G_values_nonempty (k N : ℕ) :
    {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m}.Nonempty :=
  ⟨R k N, Finset.Icc 1 N, interval_card N, rfl⟩
theorem isAPOfLength_triple {a b c : ℤ} (hab : a ≠ b) (h : a + c = b + b) :
    ({a, b, c} : Set ℤ).IsAPOfLength 3 := by
  have hbc : b ≠ c := by omega
  have hac : a ≠ c := by omega
  refine ⟨a, b - a, ?_, ?_⟩
  · simp [hab, hac, hbc]
  · ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · refine ⟨2, by norm_num, ?_⟩
        simp only [nsmul_eq_mul]
        omega
    · rintro ⟨i, hi, hz⟩
      have hi' : i < 3 := by exact_mod_cast hi
      interval_cases i <;> simp_all
      omega

/-- The repository's $3$-term AP-free predicate agrees with Mathlib's `ThreeAPFree`. -/
theorem isAPOfLengthFree_three_iff (s : Set ℤ) :
    s.IsAPOfLengthFree 3 ↔ ThreeAPFree s := by
  constructor
  · intro hs a ha b hb c hc h
    by_contra hab
    have ht : ({a, b, c} : Set ℤ) ⊆ s := by
      intro z hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hle := hs _ ht (isAPOfLength_triple hab h)
    norm_num at hle
  · intro hs t ht hAP
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hmem (i : ℕ) (hi : i < 3) : a + i • d ∈ s := by
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, rfl⟩
    have h := hs (hmem 0 (by omega)) (hmem 1 (by omega)) (hmem 2 (by omega)) (by
      simp; ring)
    have hd : d = 0 := by simpa using h.symm
    have hex : ∃ i : ℕ, i < 3 := ⟨0, by norm_num⟩
    simp [hd, hex] at heq
    rw [heq] at hcard
    simp at hcard
theorem G_attained (k N : ℕ) : ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = G k N :=
  csInf_mem (G_values_nonempty k N)
end Erdos201
end
