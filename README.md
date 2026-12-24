# Uniform Lower Bounds on Three-Term Progression-Free Subsets of Arbitrary Integer Sets, the Structure of Hosts, and Kernel-Decided Deficient Sizes (Erdős Problem #201)

**Version 0.3.0 (24 December 2026).** Version 0.2.0 is unchanged (every theorem, proof and module of 0.2.0 is byte-identical). Version 0.3.0 adds **forty** compared theorems to the two uniform bounds: twenty-five *structural* theorems, each a statement about **all** hosts (finite sets of integers) and all sizes, and fifteen kernel-decided finite statements. Both questions of Erdős Problem #201 remain **open**; nothing here proves or refutes `erdos_201.parts.ii`. The new content is summarized under [Version 0.3.0: the structure of hosts](#version-030-the-structure-of-hosts) and [Version 0.3.0: kernel-decided values](#version-030-kernel-decided-values); nineteen of the structural theorems and four of the finite statements formalize statements published in prose on 23 December 2026 in [`rolottr/erdos-201-deficient-hosts`](https://github.com/rolottr/erdos-201-deficient-hosts) (`docs/THEOREMS.md`, version 0.1.0), and the affine invariance of the level, the characterization of residue unions by admissibility, the pair criterion, and the pair bound with its clique-cover form are first published here; the hosts of 41, 60, 64, 76 and 77 points are **not** proved in Lean and stay computer-assisted results of that repository and of the public repository of the separations ([Prior work](#prior-work)).

**Version 0.2.0.** Both open questions of [Erdős Problem #201](https://www.erdosproblems.com/201) — determining the size of $G_k(N)$ (`erdos_201.parts.i`) and deciding whether $\lim_{N\to\infty} R_3(N)/G_3(N) = 1$ (`erdos_201.parts.ii`) — remain **open**. This repository proves and formalizes in Lean 4 explicit uniform lower bounds for $k = 3$ valid for **every** $N \in \mathbb{N}$:
$$1242209 \, R_3(N) \le 5120000 \, G_3(N) \qquad \left(\frac{G_3(N)}{R_3(N)} \ge \frac{1242209}{5120000} \approx 0.242619\right)$$
and the elementary consequence $31 \, R_3(N) \le 128 \, G_3(N)$ ($G_3(N)/R_3(N) \ge 31/128 = 0.2421875$). The uniform constant $1242209/5120000$ is roughly $8.25\times$ Abbott's $1/34$ bound and more than $15.5\times$ the $1/64$ bound in the existing Lean 4 Komlós–Sulyok–Szemerédi formalization.

**Correction (21 December 2026).** The prior-work notes on this page described Semchankau's Theorem 1 as holding "for every $k \ge 3$". The paper states it for integers $k > 3$ only; the case $k = 3$ of this repository is not covered by the theorem as written (see **Prior work**). The same sentence is corrected in `formalization.yaml`. No Lean file, theorem or certificate changed.

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream definitions:** `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R`, and `Erdos201.G` extracted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/201.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (file SHA-256 `87315eeb4cb561847024019428a65cec6968863f7f0f5e024924f7b5cc4c3126` and `def47ca6e921c684f5b90fab64aee3eda43b04b0b82bc5ae510207ebb1262a94`, the digests also recorded in `NOTICE` and `formalization.yaml`)  
**Prior work note:** Komlós–Sulyok–Szemerédi (1975) proved $R_k(N) \ll_k G_k(N)$ for all $k$ (with general-formula constant $2^{-15}$ for $k = 3$); Abbott (1990, cited as $1/34$ in O'Bryant 2013) refined the large-$N$ general constant to $\approx 1/34$; Semchankau (2017, arXiv:2010.04490, Theorem 1) states $G_k(n) > (1/4 + o(1)) R_k(n)$ along a subsequence of the $n$, for every integer $k > 3$ (the theorem as written does not cover $k = 3$); and 2026 Lean 4 formalizations prove `R k N ≤ 64 * G k N` for all $k \ge 2$ (`GurdjieffTrader/lean-aportes`, registered as Palomar `PALOMAR-2026-12-20-000147` and linked by `formal-conjectures` PR #10989) and the exact small values $G_3(14) = G_3(15) = G_3(16) = 7$ (`yaser92/erdos-201`) (see **Prior work** below, checked 20 December 2026 and rechecked 21 December 2026). No earlier public proof or claim of a uniform bound $G_3(N)/R_3(N) \ge 1242209/5120000$ for every $N \in \mathbb{N}$ was found on 20 December 2026 in the sources checked.

## The problem

For integers $k, N \ge 0$:

- Let $R_k(N)$ denote the maximum cardinality of a subset of $\{1, \dots, N\}$ containing no non-trivial $k$-term arithmetic progression.
- Let $G_k(N)$ denote the largest $m$ such that **every** set of $N$ integers contains a subset of size at least $m$ with no non-trivial $k$-term arithmetic progression (equivalently, the minimum of `s.maxAPFreeCard k` over all $N$-element subsets $s \subset \mathbb{Z}$).

[Erdős Problem #201](https://www.erdosproblems.com/201), first studied by Riddell (1969), asks:

1. **Part (i) (`erdos_201.parts.i`):** Determine the size of $G_k(N)$ and how it relates to $R_k(N)$.
2. **Part (ii) (`erdos_201.parts.ii`):** Is it true that $\lim_{N\to\infty} R_3(N)/G_3(N) = 1$?

In [`FormalConjectures/ErdosProblems/201.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/201.lean) and [`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean) (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`), the core definitions are:

```lean
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

noncomputable def Finset.maxAPFreeCard (k : ℕ) (s : Finset α) : ℕ :=
  open scoped Classical in
  (s.powerset.filter fun t : Finset α ↦ (t : Set α).IsAPOfLengthFree k).sup Finset.card

noncomputable def R (k N : ℕ) : ℕ :=
  (Finset.Icc (1 : ℤ) N).maxAPFreeCard k

noncomputable def G (k N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℤ, s.card = N ∧ s.maxAPFreeCard k = m}
```

## The theorems

> **Theorem (`Erdos201.uniform`).** For every natural number $N \in \mathbb{N}$,
> $$1242209 \, R_3(N) \le 5120000 \, G_3(N),$$
> i.e. $G_3(N) \ge \frac{1242209}{5120000} R_3(N) \approx 0.242619 \, R_3(N)$ uniformly for all $N$.
>
> **Corollary (`Erdos201.elementary`).** For every natural number $N \in \mathbb{N}$,
> $$31 \, R_3(N) \le 128 \, G_3(N),$$
> i.e. $G_3(N) \ge \frac{31}{128} R_3(N) = 0.2421875 \, R_3(N)$ uniformly for all $N$.

In Lean 4 (`Solution.lean`; the proofs are `Erdos201.uniform_thm` and `Erdos201.elementary_thm` in `Erdos201/Uniform.lean`):

```lean
theorem uniform (N : ℕ) : 1242209 * R 3 N ≤ 5120000 * G 3 N

theorem elementary (N : ℕ) : 31 * R 3 N ≤ 128 * G 3 N
```

### Statement fidelity and proof structure

- **Definition alignment (`Erdos201/Pinned.lean`):** Copies `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R`, and `Erdos201.G` byte-for-byte from `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (file SHA-256 `87315eeb4cb561847024019428a65cec6968863f7f0f5e024924f7b5cc4c3126` for `FormalConjectures/ErdosProblems/201.lean` and `def47ca6e921c684f5b90fab64aee3eda43b04b0b82bc5ae510207ebb1262a94` for `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`, identical to the digests in `NOTICE` and `formalization.yaml`; narrowing the imports and omitting the open conjecture declarations; `Challenge.lean` repeats the six definitions word for word), along with the equivalence `isAPOfLengthFree_three_iff` matching `Set.IsAPOfLengthFree 3` to Mathlib's `ThreeAPFree`.
- **Proof overview (10 local modules):**
  1. `Erdos201/Pinned.lean` — Upstream definitions and basic attainment/equivalence API (`G_attained`, `isAPOfLengthFree_three_iff`).
  2. `Erdos201/Ranks.lean` — Rank and tail-rank ordering of an arbitrary $N$-element set $A \subset \mathbb{Z}$ and discrete rank-sum bounds (`loss_bound`).
  3. `Erdos201/Reflection.lean` — Reflection deficits `fail A b` and double-reflection lower bounds on step multiplicities (`reflection`).
  4. `Erdos201/Clip.lean` — Clipped step-multiplicity bound (`clipped_bound`) capping the contribution of each step at threshold $3|A|/50$.
  5. `Erdos201/Arcs.lean` — Prime-field arc coding `code` over $\mathbb{Z}/p\mathbb{Z}$ for a large prime $p$ not dividing any nonzero difference of $A$, discrete balls `ball`, slope filter `allowed`, and cross-arc label separation (`labels`).
  6. `Erdos201/Fibre.lean` — Per-fibre 3-AP-free extraction (`fibre_bound`) and translation-averaged transfer inequality (`transfer`).
  7. `Erdos201/Score.lean` — Exact discrete triangle summation (`triangle`, `price_sum`) for internal progression collisions across slopes $\alpha \in \mathbb{Z}/p\mathbb{Z}$.
  8. `Erdos201/Average.lean` — Conditioning on slopes avoiding high-multiplicity steps (`choose_slope`) and paired-step accounting (`paid`).
  9. `Erdos201/Loss.lean` — Survivor count lower bound (`survivors`) combining the clipped-step bound with conditional slope averaging.
  10. `Erdos201/Uniform.lean` — Prime-field averaging comparison (`comparison`) for $|A| \ge 5$, small-$N$ closure ($N \le 4$), and the final theorems `Erdos201.uniform_thm` and `Erdos201.elementary_thm`. The public theorems `Erdos201.uniform` and `Erdos201.elementary` are declared in `Solution.lean` (see [Registry submission](#registry-submission-palomar)).


## Version 0.3.0: the structure of hosts

A *host* is a finite set of integers $A$ and its *level* is $f(A) = $ `A.maxAPFreeCard 3`, the largest size of a subset without a 3-term arithmetic progression. A size $N$ is *deficient* when `G 3 N < R 3 N`. The structural theorems are stated for every host; none is a finite table. Nineteen of them are statements of [`rolottr/erdos-201-deficient-hosts`](https://github.com/rolottr/erdos-201-deficient-hosts) (`docs/THEOREMS.md`, version 0.1.0; the lemma numbers below are those of that document), here proved in Lean 4; the other six are first published here. Each is named by its public theorem in `Solution.lean`; the proof module is given in parentheses.

| Public theorem | Statement | Proof module |
|---|---|---|
| `Erdos201.affine_invariance` | $f(k\cdot A + b) = f(A)$ for $k \ne 0$ (first published here; `Erdos201/Free.lean`) | Free |
| `Erdos201.quadratic_bound` | $2\,\lvert A\rvert \le f(A)\,(f(A)+1)$ — the inequality inside the proof of Lemma 3 (4): a host of $N$ points of level $a$ needs $N \le a(a+1)/2$ | Hosts |
| `Erdos201.M_le`, `Erdos201.G_le_iff_M`, `Erdos201.lag_of_size_ge_iff` | with $M(a)$ the largest number of points of a host of level $\le a$: $M(a) \le a(a+1)/2$ (Lemma 3 (4)); **$G_3(N) \le a \iff M(a) \ge N$** (Lemma 3 (1)); for $j \le R_3(N)$ the lag $R_3(N) - G_3(N)$ is at least $j$ iff $M(R_3(N) - j) \ge N$ (Lemma 3 (2); part (3) of that lemma is not formalized) | Level |
| `Erdos201.far_direct_sum` | **Far direct sums are additive** (Lemma 12): $f(A \cup (B + t)) = f(A) + f(B)$ when `FarShift A B t` | Unions |
| `Erdos201.defect_nonneg`, `Erdos201.lag_far_shift`, `Erdos201.lag_far_shift_le` | with the defect $D(N,M) = R_3(N) + R_3(M) - R_3(N+M) \ge 0$: $\mathrm{lag}(A \cup (B+t)) = \mathrm{lag}\,A + \mathrm{lag}\,B - D(\lvert A\rvert, \lvert B\rvert) \le \mathrm{lag}\,A + \mathrm{lag}\,B$ (Lemma 12, with the convention $D \ge 0$ of that document) | Unions |
| `Erdos201.coupled_union_lag`, `Erdos201.cross_loss_nonneg`, `Erdos201.overlap_loss_nonneg` | **Coupled-union lag formula** (Lemma 14 (2)): for *every* $A, B, t$, $\mathrm{lag}(A \cup (B+t)) = \mathrm{lag}\,A + \mathrm{lag}\,B - D + c - i$ with cross-loss $c \ge 0$ and overlap loss $i \ge 0$ | Unions |
| `Erdos201.residue_union_direct_sum` | **Residue unions are direct sums** for admissible residues (Lemma 10 (1)): $f\big(\bigcup_r (M\cdot A_r + r)\big) = \sum_r f(A_r)$ | Residues |
| `Erdos201.residue_union_iff_admissible`, `Erdos201.not_admissible_zero_one`, `Erdos201.admissible_pair_iff` | **The characterization by admissibility** (first published here; it is not in `docs/THEOREMS.md`): the identity holds for *every* choice of blocks **iff** the residue set is admissible (no non-trivial progression modulo $M$); $\{0, 1\}$ is **not** admissible mod $2$; a pair $\{r, r'\}$ is admissible iff $M \nmid 2(r' - r)$ | Residues |
| `Erdos201.lift_identity`, `Erdos201.lag_lift_pos_iff`, `Erdos201.lifts_eventually_not_deficient` | **Lift identity** (Lemma 10 (2)): $f(\mathrm{lift}\,M\,T\,A) = \lvert T\rvert \cdot f(A)$; and, by **Roth's theorem** (Mathlib's `rothNumberNat_isLittleO_id`), lifts of a fixed host of positive level have positive lag at **finitely many sizes only** | Residues, Lifts |
| `Erdos201.two_sided_parity`, `Erdos201.two_sided_le` | **Two-sided parity sets** (Lemma 14 (1)): $f(2A \cup (2B+1))$ is the largest $\lvert W_A\rvert + \lvert W_B\rvert$ over free sets under the two cross-constraints `ParityOk`; in particular $\le f(A) + f(B)$ | Dilated |
| `Erdos201.reduced_form`, `Erdos201.single_centre_blocked_iff` | **Reduced form** (Lemma 5): for odd $C$, $f(2V \cup C) = \max_{S \subseteq C \text{ free}} (\lvert S\rvert + h(S))$, where $h(S)$ (`reduced V S`) is the largest free subset of $V$ that *avoids* $S$; an odd centre is blocked iff $h(\{c\}) \le f(V) - 1$ (the sum-blocking criterion stated after Lemma 6) | Dilated |
| `Erdos201.pair_bound`, `Erdos201.pair_bound_clique_cover` | **Pair bound** (first published here; it is not in `docs/THEOREMS.md`): if $f(2V \cup C) = f(V)$ then every $c \in C$ is sum-blocking for $V$ and $h(\{c, c'\}) \le f(V) - 2$ for distinct $c, c' \in C$; **clique-cover form**: if the centres are covered by cliques of certified pairs, $\lvert C\rvert$ is at most the number of parts | Dilated |

The finite statements are listed in the next table; all twenty-five structural statements and the finite ones are generated into `Challenge.lean` and `Solution.lean` from one list (`scripts/gen_statements.py`), so the two statements of each theorem are identical by construction, and `scripts/verify_statements.py` checks that the definitions the statements reach are copied word for word into `Challenge.lean`.

The theorem `lifts_eventually_not_deficient` is the only place where an external theorem enters (Roth 1953, through Mathlib). Everything else is proved from the definitions.

## Version 0.3.0: kernel-decided values

Each upper bound below is a `false` answer of a small complete search (`Erdos201/Search.lean`: `Search.go`, with the proof `Search.maxAPFreeCard_lt` that a `false` answer bounds `maxAPFreeCard 3`), evaluated by Lean's kernel through `decide`; each lower bound is an explicit progression-free subset. No `native_decide`, no external certificate: the kernel re-runs the search.

| Public theorem | Value | Host or witness |
|---|---|---|
| `Erdos201.R_three_five`, `Erdos201.G_three_five` | $R_3(5) = 4$, $G_3(5) = 3$ | $0, 3, 5, 6, 7$ (level 3) |
| `Erdos201.R_three_eleven`, `Erdos201.G_three_eleven` | $R_3(11) = 6$, $G_3(11) = 5$ | $0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18$ (level 5) |
| `Erdos201.R_three_thirteen`, `Erdos201.G_three_thirteen_le` | $R_3(13) = 7$, $G_3(13) \le 6$ | $0, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22$ (level 6) |
| `Erdos201.R_three_fourteen`, `Erdos201.G_three_fourteen_le` | $R_3(14) = 8$, $G_3(14) \le 7$ | a 14-point subset of the 16-point host (Lean proves `hostN14.maxAPFreeCard 3 ≤ 7` through `hostN14 ⊆ hostN16`) |
| `Erdos201.R_three_sixteen`, `Erdos201.G_three_sixteen_le` | $R_3(16) = 8$, $G_3(16) \le 7$ | $0, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24$ (level 7) |
| `Erdos201.deficient_sizes` | $5, 11, 13, 14, 16$ are deficient sizes | — |
| `Erdos201.doubling_law_refuted`, `…_counterexample_two`, `…_counterexample_four` | the "law" $R_3(2N) < 2R_3(N) \Rightarrow G_3(2N) < R_3(2N)$ is false: $R_3(4) = 3 < 4 = 2R_3(2)$ but $G_3(4) = 3$; also $R_3(8) = 4 < 6$ but $G_3(8) = 4$ | Proposition 15 |
| `Erdos201.two_sided_not_direct_sum` | $f(\{0, 1, 2, 3\}) = 3 < 4 = f(\{0,1\}) + f(\{0,1\})$ | the inequality of Lemma 14 (1) can be strict |

The lower bounds $G_3(4) = 3$ and $G_3(8) = 4$ come from the quadratic bound alone ($a(a+1) < 2N$ forces $a < G_3(N)$), the upper bounds from the interval. The four hosts are the public sets of [`backlands420/erdos-201-separations`](https://github.com/backlands420/erdos-201-separations) (credited below); their levels are re-decided here, not imported.

**What is decided by the kernel and how long it takes.** The largest search in the repository is the 16-point host (12,446 nodes of `Search.go`) and $R_3(16) = 8$ (no free 9-subset of $\{1, \dots, 16\}$). A clean rebuild of the 22 local modules takes 29 s; `leanchecker` replays the heaviest module (`Erdos201.SmallHosts`) in 10 s; the export of `Solution` has 22,964 declarations and is accepted by the second kernel con-ron in 6.2 s with a peak memory of 0.62 GiB, and by nanoda in 6 s (0.73 GiB).

**What is not in Lean.** The lag-2 host of 41 points ($2\cdot[0,39) \cup \{29, 37\}$, $f = 14 < 16 = R_3(41)$; the first public release of $G_3(41) \le 14$ is due to `backlands420/erdos-201-separations`) and the deficient sizes 60, 64, 76 and 77 are verified computational companions published in [`rolottr/erdos-201-deficient-hosts`](https://github.com/rolottr/erdos-201-deficient-hosts), **not** theorems here. By the reduced form the 41-point bound needs four searches in a 39-point interval ($R_3(39) \le 14$, $h(\{29\}) \le 13$, $h(\{37\}) \le 13$, $h(\{29,37\}) \le 12$); a prototype of the same search needs 7.1 million, 3.7 million, 4.5 million and 2.3 million nodes respectively, three to four orders of magnitude beyond what the kernel checks in seconds, and the recorded searches for the larger hosts took $10^8$–$10^9$ nodes. They are therefore left out of the kernel on purpose, and the Lean theorems are kept small enough for every kernel to replay quickly.

## Evidence

| Part | Checked by | Settles | Novelty (as far as found on 2026-12-20) |
|---|---|---|---|
| `Erdos201.uniform`, `Erdos201.elementary` (`Solution.lean`; proofs `uniform_thm`, `elementary_thm` in `Erdos201/Uniform.lean`) | `lean` + Palomar's Comparator (statement identity with `Challenge.lean`) | `own-formulation` (explicit uniform $k = 3$ lower bound on the verbatim upstream `Erdos201.R` and `Erdos201.G` definitions) | `original-unclaimed` |
| the 25 structural theorems (`Erdos201/Search.lean` to `Erdos201/Dilated.lean`) | `lean` + Comparator; `leanchecker`; con-ron and nanoda on the export | statements about all hosts and all sizes, on the upstream `maxAPFreeCard 3` | 19 statements published in prose in `rolottr/erdos-201-deficient-hosts` (`docs/THEOREMS.md`, 23 December 2026) and 6 first published here; the Lean proofs are new |
| the 15 kernel-decided finite statements | the kernel alone (`decide` evaluates the search; `leanchecker`, con-ron and nanoda replay it) | the values and bounds listed above | the four hosts are public (`backlands420/erdos-201-separations`); the kernel-checked form is new |

Verification summary:

- **Lean 4 kernel check:** `scripts/lean_gate.py` builds `Erdos201.Structural` and `Solution`, verifies pinned packages in `lake-manifest.json`, replays all 21 local modules with `leanchecker`, and runs the out-of-band axiom audit (`scripts/lean/GateAudit.lean`). The 42 compared theorems of `Solution.lean` (with their backing theorems such as `Erdos201.uniform_thm` and `Erdos201.elementary_thm`) depend only on `[Classical.choice, Quot.sound, propext]`, with zero `sorry`, `admit`, `native_decide`, or custom axioms.
- **Independent checks:** Independent cross-family blind mathematical review (Antigravity / Gemini); independent cross-family blind Lean statement audit confirming byte-for-byte definition alignment with `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (Antigravity / Gemini); finite exact-arithmetic Python sanity checks on small sets and transfer integrals. For version 0.3.0: an independent cross-family proof-blind statement check, which read only `Challenge.lean`, `comparator.json` and the pinned upstream files and returned **`MATCH / NON-VACUOUS`** across all 42 compared theorems and 19 definitions ([`docs/reviews/statement_check_201_v030.md`](docs/reviews/statement_check_201_v030.md)); and an independent cross-family blind adversarial review and v2 recheck of the frozen review packet, which returned **`NO OBJECTION FOUND`** on the revised v2 packet, confirming closure of all Round-1 hygiene, metadata and provenance findings, 0 comment-stripped Lean code diffs across all 22 Lean files, and byte-for-byte verifier reproduction ([`docs/reviews/blind_review_201_v030_v2.md`](docs/reviews/blind_review_201_v030_v2.md)). All 22 `.lean` files, `comparator.json`, `lake-manifest.json` and `lean-toolchain` in this release are byte-identical to the reviewed v2 packet.

## What is not claimed

- **Erdős Problem #201 remains open.** This repository does **not** solve `erdos_201.parts.i` (determining $G_k(N)$ for general $k$) or `erdos_201.parts.ii` (the sharp asymptotic limit $\lim_{N\to\infty} R_3(N)/G_3(N) = 1$).
- **$k = 3$ only.** Only three-term arithmetic progressions are treated here; general $k \ge 4$ is not proved.
- **No optimality claim.** Neither $1242209/5120000 \approx 0.242619$ nor $31/128 = 0.2421875$ is claimed to be sharp. Semchankau's Theorem 1 gives $1/4 + o(1)$ along a subsequence, as stated for $k > 3$ (see **Prior work**); what is proved here is a bound for $k = 3$ that holds for every $N$.
- **Integer sets (matching Formal Conjectures).** Like `google-deepmind/formal-conjectures`, `Erdos201.G` is stated for finite sets of integers rather than real numbers; the standard rational-basis projection showing equivalence with finite real sets is not formalized in Lean here.
- **No upstream conjecture bridge.** Because both `erdos_201.parts.i` and `erdos_201.parts.ii` are open, no `--bridge` theorem proving either open conjecture is claimed. Statement alignment is at the level of the verbatim definitions in `Erdos201/Pinned.lean`.
- **The larger separations are not in Lean.** The lag-2 host of 41 points and the deficient sizes 60, 64, 76 and 77 (version 0.3.0's reason for existing) are not proved here; only the five small deficient sizes are kernel-decided. No host of lag three, no infinite family of deficient sizes and no second size with lag two is exhibited.
- **The structural theorems are not a numerical record.** They bound and decompose the level of a host; they do not exhibit a host beyond the public list.

## Prior work

Searched and rechecked on **2026-12-20** across: `erdosproblems.com/201`, `teorth/erdosproblems`, `erdosproblemaday.com`, `google-deepmind/formal-conjectures` (files and PRs/issues), GitHub repositories and code search, the Palomar Registry search API, arXiv, Zenodo, and OEIS (`A003002`, `A003003`, `A003004`, `A003005`). This is not a complete literature search, and we make no correctness judgments on third-party work. A recheck on 21 December 2026 (the same sources except the `erdosproblems.com` page, which was not requested) found no earlier claim of a uniform bound for all $N$; the items new since 20 December are the Palomar entry and the pull request named below.

- **J. Riddell (1969),** *On sets of numbers containing no $l$ terms in arithmetic progression*, Nieuw Arch. Wisk. (3) **17**, 204–209 (with further small values in H. L. Abbott, A. C. Liu, and J. Riddell 1974 and P. Erdős and R. L. Graham 1979, 1980). First introduced and investigated $G_k(N)$ and strict separations such as $G_3(5) = 3 < 4 = R_3(5)$ and $G_3(14) \le 7 < 8 = R_3(14)$.
- **J. Komlós, M. Sulyok, and E. Szemerédi (1975),** *Linear problems in combinatorial number theory*, Acta Math. Acad. Sci. Hungar. **26**, 113–121 ([doi:10.1007/BF01895954](https://doi.org/10.1007/BF01895954)). Proved $R_k(N) \ll_k G_k(N)$ for every $k$; for the 3-AP equation $x + z - 2y = 0$, the general coefficient formula yields constant $2^{-15}$ for large $N$.
- **H. L. Abbott (1990),** *Sidon sets*, Canad. Math. Bull. **33**, 335–341 (pp. 340–341; see also K. O'Bryant, *Integers* **13** (2013), #A18, reporting Abbott's constant $1/34$). Refined the general translation-invariant Komlós–Sulyok–Szemerédi constant, giving $(1 - 1/32 - \log(4)/64)/32 \approx 1/34$ for $k = 3$ for large $N$.
- **A. Semchankau (2017),** *Maximal subsets free of arithmetic progressions in arbitrary sets*, Math. Notes **102**, 396–402 ([arXiv:2010.04490](https://arxiv.org/abs/2010.04490), Theorem 1; full text read on 21 December 2026). As stated, for every integer $k > 3$ there is a sequence $n_1 < n_2 < \cdots$ such that $G_k(n) > (1/4 + o(1))\,R_k(n)$ for every $n$ in it, and every interval of the form $[n, n\exp((\log n)^{1/2+o(1)})]$ contains a member of the sequence. So it is a bound along a subsequence, with no explicit threshold and no uniform constant. The case $k = 3$ treated here is not covered by the theorem as written: the lemmas of the paper and the proof of Theorem 1 are all stated for $k > 3$. Along that sequence the constant tends to $1/4$, so for large $n$ it is above $1242209/5120000 \approx 0.24262$; the theorem proved here has the smaller constant but holds for $k = 3$ and for every $N$.
- **`google-deepmind/formal-conjectures`** ([`FormalConjectures/ErdosProblems/201.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/201.lean), PR #6767 merged 2026-12-15). Formalizes `Erdos201.R`, `Erdos201.G`, the open parts `erdos_201.parts.i` and `erdos_201.parts.ii`, and the KSS comparison statement `erdos_201.variants.comparison`. We extract the definitions verbatim in `Erdos201/Pinned.lean`.
- **`GurdjieffTrader/lean-aportes`** (G. Olivares Velázquez, 2026, `LeanAportes/Erdos201/`). Lean 4 formalization of the Komlós–Sulyok–Szemerédi comparison `erdos_201.variants.comparison` for all $k \ge 2$, proving `R k N ≤ 64 * G k N` ($G_k(N)/R_k(N) \ge 1/64 = 0.015625$) for all $k$ and $N \ge 1$. Registered in the Palomar Registry as [`PALOMAR-2026-12-20-000147`](https://data.palomar-registry.org/entries/PALOMAR-2026-12-20-000147-v1.json) (status `registered` when read on 21 December 2026) and linked from `FormalConjectures/ErdosProblems/201.lean` by the open `formal-conjectures` [PR #10989](https://github.com/google-deepmind/formal-conjectures/pull/10989) (20 December 2026).
- **`yaser92/erdos-201`** (Dec 2026; Palomar Registry [`PALOMAR-2026-12-19-000281`](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000281-v1.json)). Lean 4 formalization of the exact small values $G_3(14) = G_3(15) = G_3(16) = 7$. Version 0.3.0 independently re-proves the upper bound $G_3(14) \le 7$ by a kernel-evaluated search; it does not reprove the lower bound.
- **[`rolottr/erdos-201-deficient-hosts`](https://github.com/rolottr/erdos-201-deficient-hosts)** (the author's repository; tag `v0.1.0`, 23 December 2026; read on 23 December 2026). Publishes in prose, with exact Python and C checks, the deficient sizes 60, 64, 76 and 77, three independent lag-2 hosts at 41, the exact 22-set classification of $2\cdot[0,73) \cup C$, the $m = 81$ impossibility and the structural and obstruction theorems, nineteen of which version 0.3.0 formalizes (the other six structural theorems of version 0.3.0 are first published here). Not a Lean formalization; none of its hosts beyond the four small public sets is a theorem here.
- **[`erdosproblemaday.com` submissions of 20–23 December 2026](https://erdosproblemaday.com/problem/201):** the two uniform bounds (`bc6vwn`, VERIFIED, PARTIAL), the separations of `backlands420` (`8x4smr`, VERIFIED), the deficient hosts (`p2rhht`, PARTIAL: the 41-, 60- and 64-point hosts were confirmed by the referee's own solver; 76 and 77 not), four-term separations of `backlands420` (`3h4wp2`; $k = 4$, orthogonal to this repository), and a general partial result for $N < k^2$ of `jartox11` (`vq22v3`, verified 23 December 2026), whose Theorem 1 and consequence (b) include $G_3(5) \le 3 < 4 = R_3(5)$ at $k = 3$, a separation that the submission attributes to Riddell (1969); it is not used here.
- **Zenodo record 25580195** ([doi:10.5281/zenodo.25580195](https://doi.org/10.5281/zenodo.25580195), `Bitmatico`, published 23 December 2026 at 20:15 UTC; updated to version 1.1, record 25583623, [doi:10.5281/zenodo.25583623](https://doi.org/10.5281/zenodo.25583623), on 24 December 2026): *Erdős Problem 201: for every $k$, some $N$ with $G_k(N) < R_k(N)$, and explicit sets for $k = 5$ and 6*. For $k \ge 3$, with $q$ the least prime factor of $k - 1$ and $N = q(k-1) + 1$, it states $R_k(N) = N - q + 1$ and $G_k(N) \le N - q$; at $k = 3$ this is the classical separation $G_3(5) \le 3 < 4 = R_3(5)$, which the record attributes to Riddell (1969) and which this repository decides in the kernel. An AI-written preprint, not peer-reviewed, without a Lean proof; not used here.
- **[`backlands420/erdos-201-separations`](https://github.com/backlands420/erdos-201-separations)** (read on 23 December 2026; two commits, head of 22 December 2026). Public repository of separations $G_3(N) < R_3(N)$: sets of 5, 11, 13, 16, 27, 31, 35, 38, 41, 46, 55, 59, 63 and 75 points with levels 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19 and 21, among them the first public release of $G_3(41) \le 14$ (a gap of 2 at 41). Version 0.3.0 uses four of its small sets as hosts and re-decides their levels in the kernel; the 41-point set and the larger ones are credited there and not reproved.
- **Roth's theorem** (K. F. Roth, *On certain sets of integers*, J. London Math. Soc. 28 (1953), 104–109) is used, through Mathlib's formalization `rothNumberNat_isLittleO_id`, by one theorem (`Erdos201.lifts_eventually_not_deficient`).
- **Rechecks of 23 and 24 December 2026** (`erdosproblems.com/201`, `erdosproblems.ai/problems/201`, the teorth database, `erdosproblemaday.com`, `formal-conjectures` and its open pull requests, `BoltonBailey/formal-conjectures-ai-review` and its open pull requests, GitHub repositories and code search, the Palomar Registry, arXiv, Zenodo, OEIS — all 14 sources answered live on 2026-12-24T05:49Z): the problem is recorded as open with no claim; the registry holds the three entries above (`PALOMAR-2026-12-19-000281`, `PALOMAR-2026-12-20-000147`, and version 1 of this repository `PALOMAR-2026-12-22-000042`); the structural theorems of version 0.3.0 are stated in no public source other than `rolottr/erdos-201-deficient-hosts` (for nineteen of them), and no public source exhibits a deficient size beyond 77, a host of lag three, or an infinite family. Not checked: mailing lists, talks and private communication.
- **`rjwalters/lean-genius`** (`proofs/Proofs/Erdos201Problem.lean`). Lean 4 formalization of structural monotonicity properties and the trivial inequality $G_k(N) \le R_k(N)$.
- **`erdosproblems.com/201`, `teorth/erdosproblems`, `erdosproblemaday.com`, OEIS, arXiv, Zenodo, and Palomar Registry:** Problem #201 is recorded as OPEN (`teorth/erdosproblems`, `erdosproblemaday.com/problem/201`), OEIS [`A003002`](https://oeis.org/A003002)–[`A003005`](https://oeis.org/A003005) track the interval functions $R_k(N)$, and no earlier public proof or claim of a uniform bound $G_3(N)/R_3(N) \ge 1242209/5120000$ for all $N \in \mathbb{N}$ was found on 2026-12-20.

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```sh
./verify.sh
```

`verify.sh` first runs `scripts/verify_statements.py` (text only): `Challenge.lean` copies the six upstream definitions of `Erdos201/Pinned.lean` and the thirteen further definitions of the proof modules word for word, `Challenge.lean` and `Solution.lean` are what `scripts/gen_statements.py` writes, the 42 statements are identical on both sides and are those of `comparator.json`, and no proof module contains `sorry`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`, `debug.skipKernelTC` or an `axiom`. It fetches the prebuilt Mathlib cache when not already present, elaborates `Challenge.lean` and requires exactly its 42 deliberate `sorry` warnings and nothing else. It then runs `scripts/lean_gate.py`, which performs:

1. Heuristic source scan across the 21 proof files (`Erdos201/*.lean` and `Solution.lean`) and `lakefile.toml` (checking for `sorry`, `admit`, `native_decide`, `axiom`, metaprogramming, and compiler-option flags).
2. `lake build Erdos201.Structural Solution`.
3. `lake-manifest.json` pinned-revision verification.
4. Kernel replay of all 21 local modules (the ten modules of version 0.2.0, `Erdos201.Free`, `Erdos201.Search`, `Erdos201.Hosts`, `Erdos201.SmallHosts`, `Erdos201.Level`, `Erdos201.Unions`, `Erdos201.Residues`, `Erdos201.Lifts`, `Erdos201.Dilated`, `Erdos201.Structural`, `Solution`) via `leanchecker`.
5. Out-of-band axiom audit via `scripts/lean/GateAudit.lean` (loading built `.olean` files as data) on the 42 compared theorems.

`lake comparator --config comparator.json` compares the two modules statement by statement and replays `Solution` in the default kernel (`Your solution is okay!`).

GitHub Actions CI (`.github/workflows/ci.yml`) runs `bash verify.sh` on every push, tag, and pull request. `verify.sh` and `scripts/lean_gate.py` live inside this repository; an independent verifier can run its own copy of the audit scripts against the Lean sources.

Every Lean file starts with `module` and uses Lean's module system: every import is a `public import`, and each proof module exports all of its declarations with `@[expose] public section` (`scripts/lean/GateAudit.lean` exports only `main`, so that `lean --run` finds it). `lake build` with no target builds `Erdos201.Uniform`, `Erdos201.Structural` (hence all twenty `Erdos201.*` modules), `Challenge` and `Solution`.

### Registry submission (Palomar)

The repository carries the files the [Palomar registry](https://submit.palomar-registry.org) requires:

| File | Content |
|---|---|
| `Challenge.lean` | The six upstream definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R` and `Erdos201.G` (copied word for word from `Erdos201/Pinned.lean`, so the file depends on Mathlib only), the thirteen further definitions the new statements reach (copied word for word from the proof modules), and the 42 compared statements, each with a deliberate `sorry` |
| `Solution.lean` | Proofs of the 42 Challenge theorems, from `Erdos201.Structural` (no `sorry`, `admit` or `native_decide`; standard axioms only) |
| `comparator.json` | Comparator configuration: modules `Challenge` and `Solution`, the 42 theorem names, permitted axioms `propext`, `Quot.sound`, `Classical.choice` |
| `formalization.yaml` | Registry metadata (formalization.yaml v0.4) |
| `.github/workflows/palomar-preflight.yml` | Palomar's mechanical preflight (the registry's reusable `submission.yml` at a pinned commit), run on every push to `main` and by hand |

The compared theorems are partial results: Erdős Problem #201 stays open, only $k = 3$ is treated, and neither constant is claimed to be optimal. The preflight is advisory: it does not run editorial review or registration.

## AI involvement

- **Proof discovery and Lean 4 formalization:** Codex (`gpt-6.3-astra`).
- **Independent cross-family blind mathematical review:** Antigravity (Gemini).
- **Independent cross-family blind Lean statement audit:** Antigravity (Gemini).
- **Human review and publication:** Nicolas Fernando Martini reviewed the result, prior-work record, and release packaging and authorized publication.
- **Port to Lean `v4.37.0` and the module system, and registry packaging (version 0.2.0):** GLM 5.4, checked by the same kernel gate.
- **Structural modules, kernel-decided values and statement generator (version 0.3.0):** GLM 5.4, from statements published beforehand in `rolottr/erdos-201-deficient-hosts` (version 0.1.0) or fixed beforehand by the author (six, first published here); checked by the kernel gate, `leanchecker`, con-ron and nanoda.
- **Checks of version 0.3.0:** an independent cross-family proof-blind statement check of the 42 compared statements (`MATCH / NON-VACUOUS`, [`docs/reviews/statement_check_201_v030.md`](docs/reviews/statement_check_201_v030.md)) and an independent cross-family blind adversarial review and v2 recheck of the frozen review packet (`NO OBJECTION FOUND`, [`docs/reviews/blind_review_201_v030_v2.md`](docs/reviews/blind_review_201_v030_v2.md)), both by the Gemini family; no mathematical objection was found, and all Round-1 findings on the hygiene, metadata and provenance of the initial packet were verified closed in the v2 recheck.

## Citation

See [`CITATION.cff`](CITATION.cff).

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` (Palomar's supported toolchain floor is `v4.35.0-rc2`), and to Lean's module system: every Lean file starts with `module`, every import is a `public import`, and each proof module exports its declarations with `@[expose] public section`. `lake-manifest.json` was regenerated.
- Adjusted to the new toolchain: `if_pos`/`if_neg` became `ite_eq_left`/`ite_eq_right` (renamed in Lean core), `nonempty_iff_ne_empty` became `ne_empty_iff_nonempty` (renamed in Mathlib), `letI` became `have` for the local `Fact p.Prime` instance, an unused binder of `step_pay` is named `_hb`, two `<;>` became `;`, and in the upstream lemma `isAPOfLength_triple` the final `all_goals omega` became `omega` (the same tactic on the single remaining goal). No theorem statement changed, and the build has no warnings other than the two `sorry` of `Challenge.lean`.
- Added `Challenge.lean`, `Solution.lean`, `comparator.json`, a root `formalization.yaml` (replacing the `palomar/` draft) and the Palomar preflight workflow. The two headline theorems keep their public names `Erdos201.uniform` and `Erdos201.elementary`, now declared in `Solution.lean`; their proofs are `uniform_thm` and `elementary_thm` in `Erdos201/Uniform.lean`, with the same statements as before.
- `verify.sh` additionally checks that `Challenge.lean` copies the six definitions word for word, that the two statements are identical in `Challenge.lean` and `Solution.lean`, and that `Challenge.lean` elaborates with exactly two `sorry` warnings; the gate now covers `Solution` as well (11 modules replayed, four theorems audited).

## Changes in 0.3.0

- Added ten proof modules: `Erdos201/Free.lean` (`maxAPFreeCard 3` is Mathlib's additive Roth number; affine invariance; monotonicity, translation invariance and subadditivity of `R 3`), `Erdos201/Search.lean` (a complete search and the proof that a `false` answer bounds `maxAPFreeCard 3`), `Erdos201/Hosts.lean` (the quadratic bound; `G 3` tends to infinity), `Erdos201/SmallHosts.lean` (the kernel-decided values), `Erdos201/Level.lean` (`M`, lag, deficiency, the doubling law), `Erdos201/Unions.lean` (far direct sums, the defect, the coupled-union lag), `Erdos201/Residues.lean` (admissible residues, residue unions, lifts), `Erdos201/Lifts.lean` (`R 3 N = rothNumberNat N`; lifts have positive lag at finitely many sizes only), `Erdos201/Dilated.lean` (the reduced form, the pair bound, two-sided parity sets) and the umbrella `Erdos201/Structural.lean`.
- Every file, theorem and proof of version 0.2.0 is unchanged (`Erdos201/Pinned.lean` to `Erdos201/Uniform.lean`, `lake-manifest.json`, `lean-toolchain`, `scripts/`).
- `Challenge.lean` states 42 theorems (two of version 0.2.0, 40 new); `Solution.lean` proves them; `comparator.json` names them. Both files are generated by `scripts/gen_statements.py` and checked by `scripts/verify_statements.py`. The internal theorems that share a public name are renamed with the suffix `_thm` in the proof modules (for example `M_le_thm`); `uniform_thm` and `elementary_thm` were already named so.
- `formalization.yaml` is now **source-based**: no `original-proof` entry; the public repository of the separations is credited with `independently-proves` for the four hosts whose levels are re-decided, `yaser92/erdos-201` with `independently-proves` for the upper bound `G 3 14 <= 7`, Roth's theorem and Mathlib's formalization of it as the dependency of one theorem, the nineteen structural theorems and four finite statements that appear in `docs/THEOREMS.md` of `rolottr/erdos-201-deficient-hosts` with `formalizes` (published there in prose on 23 December 2026), the six structural theorems first published here as a second `other` entry, the Zenodo preprint and the reader submission that independently give the small separation $G_3(5) < R_3(5)$ with `independently-proves`, and the uniform bounds of version 0.2.0 as an `other` entry (first presented in this repository). The docstrings cite `docs/THEOREMS.md` by its own lemma numbers; no statement or proof changed when they were corrected.
- `verify.sh` checks the 42 statements and replays 21 modules; the gate audits the 42 compared theorems. The preflight workflow carries a new request id.

## License

Original code and Lean 4 proofs in this repository are licensed under the [MIT License](LICENSE) (`Copyright (c) 2026 Nicolas Fernando Martini`).  
`Erdos201/Pinned.lean` contains verbatim definition and API excerpts from `google-deepmind/formal-conjectures` licensed under the Apache License, Version 2.0; see [`NOTICE`](NOTICE) for full attribution.

Contact: open an issue in this repository, or email `nmartini.dev@gmail.com`.
