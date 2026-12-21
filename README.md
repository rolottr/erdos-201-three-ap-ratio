# Uniform Lower Bounds on Three-Term Progression-Free Subsets of Arbitrary Integer Sets (Erdős Problem #201)

**Version 0.2.0.** Both open questions of [Erdős Problem #201](https://www.erdosproblems.com/201) — determining the size of $G_k(N)$ (`erdos_201.parts.i`) and deciding whether $\lim_{N\to\infty} R_3(N)/G_3(N) = 1$ (`erdos_201.parts.ii`) — remain **open**. This repository proves and formalizes in Lean 4 explicit uniform lower bounds for $k = 3$ valid for **every** $N \in \mathbb{N}$:
$$1242209 \, R_3(N) \le 5120000 \, G_3(N) \qquad \left(\frac{G_3(N)}{R_3(N)} \ge \frac{1242209}{5120000} \approx 0.242619\right)$$
and the elementary consequence $31 \, R_3(N) \le 128 \, G_3(N)$ ($G_3(N)/R_3(N) \ge 31/128 = 0.2421875$). The uniform constant $1242209/5120000$ is roughly $8.25\times$ Abbott's $1/34$ bound and more than $15.5\times$ the $1/64$ bound in the existing Lean 4 Komlós–Sulyok–Szemerédi formalization.

**Correction (21 December 2026).** The prior-work notes on this page described Semchankau's Theorem 1 as holding "for every $k \ge 3$". The paper states it for integers $k > 3$ only; the case $k = 3$ of this repository is not covered by the theorem as written (see **Prior work**). The same sentence is corrected in `formalization.yaml`. No Lean file, theorem or certificate changed.

**Author:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)  
**Upstream definitions:** `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R`, and `Erdos201.G` extracted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/201.lean) at commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`  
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

- **Definition alignment (`Erdos201/Pinned.lean`):** Copies `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R`, and `Erdos201.G` byte-for-byte from `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (narrowing the imports and omitting the open conjecture declarations), along with the equivalence `isAPOfLengthFree_three_iff` matching `Set.IsAPOfLengthFree 3` to Mathlib's `ThreeAPFree`.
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

## Evidence

| Part | Checked by | Settles | Novelty (as far as found on 2026-12-20) |
|---|---|---|---|
| `Erdos201.uniform`, `Erdos201.elementary` (`Solution.lean`; proofs `uniform_thm`, `elementary_thm` in `Erdos201/Uniform.lean`) | `lean` + Palomar's Comparator (statement identity with `Challenge.lean`) | `own-formulation` (explicit uniform $k = 3$ lower bound on the verbatim upstream `Erdos201.R` and `Erdos201.G` definitions) | `original-unclaimed` |

Verification summary:

- **Lean 4 kernel check:** `scripts/lean_gate.py` builds `Erdos201.Uniform` and `Solution`, verifies pinned packages in `lake-manifest.json`, replays all 11 local modules with `leanchecker`, and runs the out-of-band axiom audit (`scripts/lean/GateAudit.lean`). The four audited theorems (`Erdos201.uniform_thm`, `Erdos201.elementary_thm`, and their public names `Erdos201.uniform` and `Erdos201.elementary` in `Solution.lean`) depend only on `[Classical.choice, Quot.sound, propext]`, with zero `sorry`, `admit`, `native_decide`, or custom axioms.
- **Independent checks:** Independent cross-family blind mathematical review (Antigravity / Gemini); independent cross-family blind Lean statement audit confirming byte-for-byte definition alignment with `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (Antigravity / Gemini); finite exact-arithmetic Python sanity checks on small sets and transfer integrals.

## What is not claimed

- **Erdős Problem #201 remains open.** This repository does **not** solve `erdos_201.parts.i` (determining $G_k(N)$ for general $k$) or `erdos_201.parts.ii` (the sharp asymptotic limit $\lim_{N\to\infty} R_3(N)/G_3(N) = 1$).
- **$k = 3$ only.** Only three-term arithmetic progressions are treated here; general $k \ge 4$ is not proved.
- **No optimality claim.** Neither $1242209/5120000 \approx 0.242619$ nor $31/128 = 0.2421875$ is claimed to be sharp. Semchankau's Theorem 1 gives $1/4 + o(1)$ along a subsequence, as stated for $k > 3$ (see **Prior work**); what is proved here is a bound for $k = 3$ that holds for every $N$.
- **Integer sets (matching Formal Conjectures).** Like `google-deepmind/formal-conjectures`, `Erdos201.G` is stated for finite sets of integers rather than real numbers; the standard rational-basis projection showing equivalence with finite real sets is not formalized in Lean here.
- **No upstream conjecture bridge.** Because both `erdos_201.parts.i` and `erdos_201.parts.ii` are open, no `--bridge` theorem proving either open conjecture is claimed. Statement alignment is at the level of the verbatim definitions in `Erdos201/Pinned.lean`.

## Prior work

Searched and rechecked on **2026-12-20** across: `erdosproblems.com/201`, `teorth/erdosproblems`, `erdosproblemaday.com`, `google-deepmind/formal-conjectures` (files and PRs/issues), GitHub repositories and code search, the Palomar Registry search API, arXiv, Zenodo, and OEIS (`A003002`, `A003003`, `A003004`, `A003005`). This is not a complete literature search, and we make no correctness judgments on third-party work. A recheck on 21 December 2026 (the same sources except the `erdosproblems.com` page, plus Formal Conjectures pull requests) found no earlier claim of a uniform bound for all $N$; the items new since 20 December are the Palomar entry and pull request named below.

- **J. Riddell (1969),** *On sets of numbers containing no $l$ terms in arithmetic progression*, Nieuw Arch. Wisk. (3) **17**, 204–209 (with further small values in H. L. Abbott, A. C. Liu, and J. Riddell 1974 and P. Erdős and R. L. Graham 1979, 1980). First introduced and investigated $G_k(N)$ and strict separations such as $G_3(5) = 3 < 4 = R_3(5)$ and $G_3(14) \le 7 < 8 = R_3(14)$.
- **J. Komlós, M. Sulyok, and E. Szemerédi (1975),** *Linear problems in combinatorial number theory*, Acta Math. Acad. Sci. Hungar. **26**, 113–121 ([doi:10.1007/BF01895954](https://doi.org/10.1007/BF01895954)). Proved $R_k(N) \ll_k G_k(N)$ for every $k$; for the 3-AP equation $x + z - 2y = 0$, the general coefficient formula yields constant $2^{-15}$ for large $N$.
- **H. L. Abbott (1990),** *Sidon sets*, Canad. Math. Bull. **33**, 335–341 (pp. 340–341; see also K. O'Bryant, *Integers* **13** (2013), #A18, reporting Abbott's constant $1/34$). Refined the general translation-invariant Komlós–Sulyok–Szemerédi constant, giving $(1 - 1/32 - \log(4)/64)/32 \approx 1/34$ for $k = 3$ for large $N$.
- **A. Semchankau (2017),** *Maximal subsets free of arithmetic progressions in arbitrary sets*, Math. Notes **102**, 396–402 ([arXiv:2010.04490](https://arxiv.org/abs/2010.04490), Theorem 1; full text read on 21 December 2026). As stated, for every integer $k > 3$ there is a sequence $n_1 < n_2 < \cdots$ such that $G_k(n) > (1/4 + o(1))\,R_k(n)$ for every $n$ in it, and every interval of the form $[n, n\exp((\log n)^{1/2+o(1)})]$ contains a member of the sequence. So it is a bound along a subsequence, with no explicit threshold and no uniform constant. The case $k = 3$ treated here is not covered by the theorem as written: the lemmas of the paper and the proof of Theorem 1 are all stated for $k > 3$. Along that sequence the constant tends to $1/4$, so for large $n$ it is above $1242209/5120000 \approx 0.24262$; the theorem proved here has the smaller constant but holds for $k = 3$ and for every $N$.
- **`google-deepmind/formal-conjectures`** ([`FormalConjectures/ErdosProblems/201.lean`](https://github.com/google-deepmind/formal-conjectures/blob/ecc6eb8fff91580c0a16ad135adae1d1323b2c35/FormalConjectures/ErdosProblems/201.lean), PR #6767 merged 2026-12-15). Formalizes `Erdos201.R`, `Erdos201.G`, the open parts `erdos_201.parts.i` and `erdos_201.parts.ii`, and the KSS comparison statement `erdos_201.variants.comparison`. We extract the definitions verbatim in `Erdos201/Pinned.lean`.
- **`GurdjieffTrader/lean-aportes`** (G. Olivares Velázquez, 2026, `LeanAportes/Erdos201/`). Lean 4 formalization of the Komlós–Sulyok–Szemerédi comparison `erdos_201.variants.comparison` for all $k \ge 2$, proving `R k N ≤ 64 * G k N` ($G_k(N)/R_k(N) \ge 1/64 = 0.015625$) for all $k$ and $N \ge 1$. Registered in the Palomar Registry as [`PALOMAR-2026-12-20-000147`](https://data.palomar-registry.org/entries/PALOMAR-2026-12-20-000147-v1.json) (status `registered` when read on 21 December 2026) and linked from `FormalConjectures/ErdosProblems/201.lean` by the open `formal-conjectures` [PR #10989](https://github.com/google-deepmind/formal-conjectures/pull/10989) (20 December 2026).
- **`yaser92/erdos-201`** (Dec 2026; Palomar Registry [`PALOMAR-2026-12-19-000281`](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000281-v1.json)). Lean 4 formalization of the exact small values $G_3(14) = G_3(15) = G_3(16) = 7$.
- **`rjwalters/lean-genius`** (`proofs/Proofs/Erdos201Problem.lean`). Lean 4 formalization of structural monotonicity properties and the trivial inequality $G_k(N) \le R_k(N)$.
- **`erdosproblems.com/201`, `teorth/erdosproblems`, `erdosproblemaday.com`, OEIS, arXiv, Zenodo, and Palomar Registry:** Problem #201 is recorded as OPEN (`teorth/erdosproblems`, `erdosproblemaday.com/problem/201`), OEIS [`A003002`](https://oeis.org/A003002)–[`A003005`](https://oeis.org/A003005) track the interval functions $R_k(N)$, and no earlier public proof or claim of a uniform bound $G_3(N)/R_3(N) \ge 1242209/5120000$ for all $N \in \mathbb{N}$ was found on 2026-12-20.

## How to verify

Requires [elan](https://github.com/leanprover/elan) (toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0`, Mathlib `v4.37.0` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and Python 3:

```sh
./verify.sh
```

`verify.sh` first checks (text only) that `Challenge.lean` copies the six upstream definitions of `Erdos201/Pinned.lean` word for word and that the two statements are identical in `Challenge.lean` and `Solution.lean`, fetches the prebuilt Mathlib cache when not already present, elaborates `Challenge.lean` and requires exactly its two deliberate `sorry` warnings and nothing else. It then runs `scripts/lean_gate.py`, which performs:

1. Heuristic source scan across all 11 proof files (`Erdos201/*.lean` and `Solution.lean`) and `lakefile.toml` (checking for `sorry`, `admit`, `native_decide`, `axiom`, metaprogramming, and compiler-option flags).
2. `lake build Erdos201.Uniform Solution`.
3. `lake-manifest.json` pinned-revision verification.
4. Kernel replay of all 11 local modules (`Erdos201.Arcs`, `Erdos201.Average`, `Erdos201.Clip`, `Erdos201.Fibre`, `Erdos201.Loss`, `Erdos201.Pinned`, `Erdos201.Ranks`, `Erdos201.Reflection`, `Erdos201.Score`, `Erdos201.Uniform`, `Solution`) via `leanchecker`.
5. Out-of-band axiom audit via `scripts/lean/GateAudit.lean` (loading built `.olean` files as data) on `Erdos201.uniform_thm`, `Erdos201.elementary_thm`, and their public names `Erdos201.uniform` and `Erdos201.elementary`.

GitHub Actions CI (`.github/workflows/ci.yml`) runs `bash verify.sh` on every push, tag, and pull request. `verify.sh` and `scripts/lean_gate.py` live inside this repository; an independent verifier can run its own copy of the audit scripts against the Lean sources.

Every Lean file starts with `module` and uses Lean's module system: every import is a `public import`, and each proof module exports all of its declarations with `@[expose] public section` (`scripts/lean/GateAudit.lean` exports only `main`, so that `lean --run` finds it). `lake build` with no target builds `Erdos201.Uniform` (hence all ten `Erdos201.*` modules), `Challenge` and `Solution`.

### Registry submission (Palomar)

The repository carries the files the [Palomar registry](https://submit.palomar-registry.org) requires:

| File | Content |
|---|---|
| `Challenge.lean` | The six upstream definitions `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Finset.maxAPFreeCard`, `Erdos201.R` and `Erdos201.G` (copied word for word from `Erdos201/Pinned.lean`, so the file depends on Mathlib only) and the two headline statements `Erdos201.uniform` and `Erdos201.elementary`, each with a deliberate `sorry` |
| `Solution.lean` | Proofs of the two Challenge theorems, from `Erdos201.Uniform` (no `sorry`, `admit` or `native_decide`; standard axioms only) |
| `comparator.json` | Comparator configuration: modules `Challenge` and `Solution`, the two theorem names, permitted axioms `propext`, `Quot.sound`, `Classical.choice` |
| `formalization.yaml` | Registry metadata (formalization.yaml v0.4) |
| `.github/workflows/palomar-preflight.yml` | Palomar's mechanical preflight (the registry's reusable `submission.yml` at a pinned commit), run on every push to `main` and by hand |

The compared theorems are partial results: Erdős Problem #201 stays open, only $k = 3$ is treated, and neither constant is claimed to be optimal. The preflight is advisory: it does not run editorial review or registration.

## AI involvement

- **Proof discovery and Lean 4 formalization:** Codex (`gpt-6.3-astra`).
- **Independent cross-family blind mathematical review:** Antigravity (Gemini).
- **Independent cross-family blind Lean statement audit:** Antigravity (Gemini).
- **Human review and publication:** Nicolas Fernando Martini reviewed the result, prior-work record, and release packaging and authorized publication.
- **Port to Lean `v4.37.0` and the module system, and registry packaging (version 0.2.0):** GLM 5.4, checked by the same kernel gate.

## Citation

See [`CITATION.cff`](CITATION.cff).

## Changes in 0.2.0

- Ported the project from Lean and Mathlib `v4.34.1` to `v4.37.0` (Palomar's supported toolchain floor is `v4.35.0-rc2`), and to Lean's module system: every Lean file starts with `module`, every import is a `public import`, and each proof module exports its declarations with `@[expose] public section`. `lake-manifest.json` was regenerated.
- Adjusted to the new toolchain: `if_pos`/`if_neg` became `ite_eq_left`/`ite_eq_right` (renamed in Lean core), `nonempty_iff_ne_empty` became `ne_empty_iff_nonempty` (renamed in Mathlib), `letI` became `have` for the local `Fact p.Prime` instance, an unused binder of `step_pay` is named `_hb`, two `<;>` became `;`, and in the upstream lemma `isAPOfLength_triple` the final `all_goals omega` became `omega` (the same tactic on the single remaining goal). No theorem statement changed, and the build has no warnings other than the two `sorry` of `Challenge.lean`.
- Added `Challenge.lean`, `Solution.lean`, `comparator.json`, a root `formalization.yaml` (replacing the `palomar/` draft) and the Palomar preflight workflow. The two headline theorems keep their public names `Erdos201.uniform` and `Erdos201.elementary`, now declared in `Solution.lean`; their proofs are `uniform_thm` and `elementary_thm` in `Erdos201/Uniform.lean`, with the same statements as before.
- `verify.sh` additionally checks that `Challenge.lean` copies the six definitions word for word, that the two statements are identical in `Challenge.lean` and `Solution.lean`, and that `Challenge.lean` elaborates with exactly two `sorry` warnings; the gate now covers `Solution` as well (11 modules replayed, four theorems audited).

## License

Original code and Lean 4 proofs in this repository are licensed under the [MIT License](LICENSE) (`Copyright (c) 2026 Nicolas Fernando Martini`).  
`Erdos201/Pinned.lean` contains verbatim definition and API excerpts from `google-deepmind/formal-conjectures` licensed under the Apache License, Version 2.0; see [`NOTICE`](NOTICE) for full attribution.

Contact: open an issue in this repository, or email `nmartini.dev@gmail.com`.
