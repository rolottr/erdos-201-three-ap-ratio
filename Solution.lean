module

public import Erdos201.Uniform

/-!
# Solution: Erdős Problem #201 — uniform `k = 3` lower bounds for `G 3 N / R 3 N`

Proves the two theorems stated in `Challenge.lean`. Each proof is the corresponding theorem of
the project: `uniform_thm` and `elementary_thm` from `Erdos201/Uniform.lean`, the last of the ten
modules `Erdos201/Pinned.lean` to `Erdos201/Uniform.lean`. The statements are the same as in
`Challenge.lean`, and the definitions they mention (`Erdos201.R`, `Erdos201.G`,
`Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree` and
`Finset.maxAPFreeCard`) are those of `Erdos201/Pinned.lean`, whose text `Challenge.lean` copies.
There is no `sorry`, `admit` or `native_decide` in this file or in anything it imports, and the
two theorems depend only on `propext`, `Classical.choice` and `Quot.sound`
(`scripts/lean_gate.py` checks this out of band).
-/

@[expose] public section

namespace Erdos201

theorem uniform (N : ℕ) : 1242209 * R 3 N ≤ 5120000 * G 3 N :=
  uniform_thm N

theorem elementary (N : ℕ) : 31 * R 3 N ≤ 128 * G 3 N :=
  elementary_thm N

end Erdos201

end
