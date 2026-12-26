module

public import Erdos201.Uniform
public import Erdos201.Free
public import Erdos201.Search
public import Erdos201.Hosts
public import Erdos201.SmallHosts
public import Erdos201.Level
public import Erdos201.Unions
public import Erdos201.Residues
public import Erdos201.Lifts
public import Erdos201.Dilated
public import Erdos201.Proxy

/-!
# The structure of hosts: the umbrella module (versions 0.3.0 and 0.4.0)

This module imports every proof module of the repository. `Solution.lean` proves the compared
theorems of `Challenge.lean` from the theorems gathered here:

* `Erdos201/Uniform.lean`: the two uniform lower bounds `1242209 * R 3 N ≤ 5120000 * G 3 N` and
  `31 * R 3 N ≤ 128 * G 3 N` (version 0.2.0, unchanged);
* `Erdos201/Free.lean`: `maxAPFreeCard 3` is Mathlib's additive Roth number; affine invariance
  `f(k • A + b) = f(A)`; monotonicity, translation invariance and subadditivity of `R 3`;
* `Erdos201/Search.lean`: a complete search for progression-free subsets of a list, and the proof
  that a `false` answer bounds `maxAPFreeCard 3`;
* `Erdos201/Hosts.lean`: the quadratic bound `2 * |A| ≤ f(A) * (f(A) + 1)`, `G 3` tends to
  infinity, a set of `N ≥ (a (a + 1))/2 + 1` points has level more than `a`;
* `Erdos201/SmallHosts.lean`: the kernel-decided values `R 3 N` for `N = 2, 4, 5, 8, 11, 13, 14, 16`
  and the levels of the public hosts of `5, 11, 13, 16` points (and a bound for one of `14`
  points); the deficient sizes;
* `Erdos201/Level.lean`: `M a`, the largest number of points of level at most `a`; `G 3 N ≤ a ↔
  N ≤ M a`; lag and deficiency; the refutation of the naive doubling law (Proposition 15 of
  the deficient-hosts notes, `docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` (version 0.1.0));
* `Erdos201/Unions.lean`: far direct sums are additive; the defect of `R 3` and the lag of a
  direct sum (Lemma 12 of the deficient-hosts notes); the lag of a coupled union (Lemma 14 (2));
* `Erdos201/Residues.lean`: residue unions with admissible residues are direct sums (Lemma 10
  (1) of the deficient-hosts notes), the characterization by admissibility (first published
  here), the lift identity (Lemma 10 (2)), the criterion for a pair of residues (first
  published here);
* `Erdos201/Lifts.lean`: `R 3` is Mathlib's `rothNumberNat`; lifts of a fixed host have positive
  lag at finitely many sizes only (Roth's theorem);
* `Erdos201/Dilated.lean`: the reduced form of a dilated host (Lemma 5 of the deficient-hosts
  notes), the pair bound and its clique-cover form (first published here), two-sided parity
  sets (Lemma 14 (1));
* `Erdos201/Proxy.lean` (version 0.4.0): every finite set of a vector space over `ℚ` (in
  particular of the reals) has an integer proxy with the same `maxAPFreeCard k` for every `k`;
  the integer guarantee `G k N` is the guarantee of every such space, and Riddell's real-valued
  function equals `Erdos201.G`; an injective homomorphism of abelian groups never changes a level.
-/
