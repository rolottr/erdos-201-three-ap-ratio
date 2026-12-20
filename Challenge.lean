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
# Challenge: Erdős Problem #201 — uniform `k = 3` lower bounds for `G 3 N / R 3 N`

[Erdős Problem #201](https://www.erdosproblems.com/201) compares two functions for sets without a
`k`-term arithmetic progression: `R k N`, the largest size of such a subset of `{1, …, N}`, and
`G k N`, the largest `m` such that every set of `N` integers contains such a subset of size `m`.
Both of its questions are open and are **not** claimed here: `erdos_201.parts.i`, the size of
`G k N`, and `erdos_201.parts.ii`, whether `R 3 N / G 3 N` tends to `1`.

This file states two uniform lower bounds for `k = 3`. Each is left as a `sorry` here and proved
in `Solution.lean`. The six definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`,
`Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R` and `Erdos201.G` are copied word for
word from `Erdos201/Pinned.lean`, which copies them from
`FormalConjectures/ErdosProblems/201.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` of google-deepmind/formal-conjectures
(commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), so that this file depends on Mathlib only.

| Declaration | Meaning |
|---|---|
| `Erdos201.uniform` | `1242209 * R 3 N ≤ 5120000 * G 3 N` for every `N`, that is `G 3 N ≥ 0.2426… * R 3 N` |
| `Erdos201.elementary` | `31 * R 3 N ≤ 128 * G 3 N` for every `N`, that is `G 3 N ≥ 31/128 * R 3 N` |
-/

@[expose] public section

-- Definition extracts from google-deepmind/formal-conjectures at ecc6eb8fff91580c0a16ad135adae1d1323b2c35.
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

/-- For every `N`, `1242209 * R 3 N ≤ 5120000 * G 3 N`. -/
theorem uniform (N : ℕ) : 1242209 * R 3 N ≤ 5120000 * G 3 N := by
  sorry

/-- For every `N`, `31 * R 3 N ≤ 128 * G 3 N`. -/
theorem elementary (N : ℕ) : 31 * R 3 N ≤ 128 * G 3 N := by
  sorry

end Erdos201

end
