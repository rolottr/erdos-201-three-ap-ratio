# Blind Cross-Family Adversarial Review (v2 Recheck) — Erdős #201(ii) v0.3.0 Lean 4 Packet

> *Note (publication copy): local filesystem paths, temporary output paths, and internal model/tool names were removed before archiving this report. All SHA-256 digests, audit tables, findings, dispositions, and the verdict are preserved.*

- **Reviewer:** Independent cross-family blind reviewer (Gemini family)
- **Date:** 2026-12-23
- **v2 `SHA256SUMS` digest:** `9d40b9949b0c55f89ae02f480749c504c953c03df369a94762348ef5585834f0` (64 hashed files, 65 files on disk, 0 extra/missing, 0 binaries; 64/64 pass `shasum -a 256 -c SHA256SUMS`)
- **v1 `SHA256SUMS` digest:** `93d6cd4a7552e82f2953745fa884dbb66b34df4661d24145b68e90021ea8cf80` (55/55 untouched, all `OK`)
- **Inputs read:** Frozen v1 and v2 packet directories only (no author branch history, attempt logs, or other reviews).

## Verdict

**`NO OBJECTION FOUND`**

All three Round-1 blocking findings and all non-blocking/docstring findings are cleanly closed on the frozen v2 digest. Comment-stripped Lean code across all 22 Lean files and `comparator.json` is byte-identical to v1 (docstring/comment diffs only), all refreshed Lean/comparator/second-kernel/schema logs pass, and Gate-0 re-execution matches byte-for-byte in read-only mode.

---

## 1. Integrity, Code Identity & Gate-0 Re-Execution

| Check | Result |
|---|---|
| v1 `SHA256SUMS` untouched | `93d6cd4a7552e82f2953745fa884dbb66b34df4661d24145b68e90021ea8cf80` (55/55 `OK`) |
| v2 `SHA256SUMS` digest & inventory | `9d40b9949b0c55f89ae02f480749c504c953c03df369a94762348ef5585834f0` (64 hashed files, 65 on disk, 0 extra/missing, 0 binaries, 64/64 `OK`) |
| Comment-stripped Lean code identity (v1 vs v2) | **0 code diffs** across all 22 Lean files (`Challenge.lean`, `Solution.lean`, 20 `Erdos201/*.lean`); raw diffs exist in 10 files (docstrings/comments only) |
| `comparator.json` identity (v1 vs v2) | Byte-identical (`f1cd64f6d58353425f46de759e9ea6532b2ef291fdd054e126bfa770d373c225`) |
| Gate-0 verifier run (`--timeout 20 --mem 2G`) | `RESULT: PASS (0 error(s), 0 warning(s))`, `exit_code: 0`, `wall_seconds: 0.449` |
| `stdout_sha256` match vs `gate0_receipt.json` | Exact byte-for-byte match: `674a6eb1427e99d20ffefb2625d5c7ad47be1c25e3b267a463da3a62c5f5d137` (1486 bytes) |
| Packet integrity check | `RESULT: PASS (0 error(s), 0 warning(s))` |
| `verify.py --self-test --expect-exit-10` | 32/32 genuine planted failures caught with `VIOLATION:`, `CONTROL_OK: all 32 restored controls pass`, exit `10` |
| Read-only non-mutating `constants.json` check | Verified: `constants.json` mtime/size unchanged on live run (`1798060696 2494`), and `verify.py` exits `0` (`RESULT: PASS`) inside a `chmod -R a-w` read-only copy |
| `lean/scripts/verify_statements.py` | `RESULT: PASS` (6 upstream defs, 13 further defs, `gen_statements.py --check`, 42 identical statements, 0 banned constructs) |

---

## 2. Closure of Round-1 Blocking Findings

1. **Blocking Finding 1 (encoded marker list & hygiene) — CLOSED.**
   - The encoded marker list was completely removed from `verify.py`.
   - `verify.py:961-973` uses 18 generic environment-class regexes (home/system paths, host/user patterns, unit-runner/cgroup/CPU-pin patterns) with 0 internal names and 0 hits.
   - Independent scan across all 65 v2 files finds **0** hostnames, usernames, local paths, CPU-pinning rails, or internal branch/tool identifiers. Author/contact and model-family disclosures appear solely where required by the Palomar Registry metadata (`lean/formalization.yaml`, `lean/README.md`, `lean/CITATION.cff`), and this scope is explicitly disclosed in `README.md` and `claim.md` §5.

2. **Blocking Finding 2 (`formalization.yaml` & release metadata) — CLOSED.**
   - Added `lean/formalization.yaml` (SHA-256 `b3fc8d942696ad72ade18eb99425765dbc2f6f44148c43978034a2a5252144ed`), `lean/README.md`, `lean/NOTICE`, `lean/LICENSE`, `lean/CITATION.cff`, and `lean/.github/workflows/palomar-preflight.yml`.
   - Confirmed strictly pure `source-based` provenance (`result_origin = source-based`): **0** occurrences of `original-proof` anywhere in `lean/formalization.yaml`; 17 sources (`formalizes`: 1, `independently-proves`: 4, `background`: 6, `other`: 6); all 42 compared theorems covered in `alignment`.
   - Confirmed both pinned upstream SHA-256 digests (`87315eeb4cb561847024019428a65cec6968863f7f0f5e024924f7b5cc4c3126` and `def47ca6e921c684f5b90fab64aee3eda43b04b0b82bc5ae510207ebb1262a94`) match identically across `lean/formalization.yaml:225-226`, `lean/README.md:12, 70`, and `lean/NOTICE:14, 19`.
   - `gate/logs/formalization_validation.txt` matches the exact SHA-256 of `lean/formalization.yaml` and records `ok -- validation done` against both official schemas (`formalization.schema.json`, `v0.4.schema.json`) and 6/6 `PASS` under `PalomarRegistry/PalomarSubmission` (`7bed2344ec58`).

3. **Blocking Finding 3 (Working labels & provenance attribution) — CLOSED.**
   - Independent grep confirms **0** occurrences of internal working labels across all public Lean files, manuscripts, and metadata (enforced by `verify.py:1041` across 38 files + planted self-test).
   - Verbatim `sources/DEFICIENT_HOSTS_THEOREMS_v0.1.0.md` (SHA-256 `c8fc069f314b8153da0d2dd99c5a482a2e8843010b0f732927ae4589d4cb5e7a`) is included and verified.
   - All 19 structural + 4 finite statements present in `rolottr/erdos-201-deficient-hosts` `v0.1.0` (`docs/THEOREMS.md`, commit `7ff2d8515fbd1405b46dfd248889afe5be9f11b0`) are cited by that document's actual labels (Lemmas 3, 5, 10, 12, 14, remark after Lemma 6, Proposition 15).
   - All 6 structural theorems absent from `docs/THEOREMS.md` (`affine_invariance`, `residue_union_iff_admissible`, `not_admissible_zero_one`, `admissible_pair_iff`, `pair_bound`, `pair_bound_clique_cover`) are cleanly separated and attributed as *first published here* under their own `other` source entry in `lean/formalization.yaml` (enforced by planted self-test).

---

## 3. Closure of Non-Blocking & Docstring Notes

- **`hostN14` wording:** `claim.md:62-64`, `lean/README.md:107`, `lean/Challenge.lean:296`, and `verify.py` now accurately state that Lean proves `hostN14.maxAPFreeCard 3 ≤ 7` via `hostN14 ⊆ hostN16`, with exact level `7` recomputed by `verify.py`.
- **Same-day prior work:** Zenodo record `25580195` (`doi:10.5281/zenodo.25580195`, Bitmatico) and `erdosproblemaday.com` submission `vq22v3` (`jartox11`) are accurately credited (`independently-proves`, not used) in `prior_work.md`, `claim.md`, `lean/README.md`, and `lean/formalization.yaml`.
- **Internal review narration & temporary paths:** Removed from `claim.md`, `prior_work.md`, `README.md`, `lean/README.md`, and `lean/formalization.yaml`.
- **Proof-blind statement check docstring notes (S1, S2, S3):** Confirmed fixed in `lean/Challenge.lean` (`admissible_pair_iff` at line 199, `two_sided_le` at line 229, `coupled_union_lag` / `overlap_loss_nonneg` at lines 169 & 179) and mirrored in `Solution.lean` / proof modules.
- **Refreshed gate logs:** All gates were re-run after docstring edits (`lake_build.log`: 29.4 s, 42 deliberate `Challenge.lean` `sorry` warnings only; `lake_comparator.log`: 38.3 s, `Your solution is okay!`; `verify.log`: 70.0 s, `RESULT: PASS` x2; `lean_gate.log`: 69.7 s, `RESULT: PASS`; `leanchecker.log`: 21 local modules OK, max 10 s; `second_kernels.log`: `con-ron` 22,964 decls / 630.1 MiB, `Challenge` declined on `sorryAx` / 106.3 MiB, `nanoda` accepted / 748.8 MiB).

---

## 4. Minor Cosmetic Notes (Strictly Non-Blocking)

1. `lean/formalization.yaml:362`: mentioned `scripts/verify.sh`; the repository script is `./verify.sh` at root (fixed in the public v0.3.0 release commit).
2. `lean/Challenge.lean:199` (docstring of `admissible_pair_iff`): says `"when M is even exactly the pairs with r' - r = M / 2 are not"` for distinct `r, r' ∈ {0, …, M - 1}` — strictly `|r' - r| = M / 2` when `r > r'`; the formal statement `r = r' ∨ ¬ M ∣ 2 * (r' - r)` is exact and symmetric.
3. `lean/formalization.yaml:398` & `lean/README.md:215`: noted that the revised packet had not yet been re-reviewed (accurate at freeze time; updated in the public v0.3.0 release commit without changing any Lean code).

---

## 5. What I Did Not Check

- Did not re-run `lake build`, `lake comparator`, `leanchecker`, `con-ron`, or `nanoda` locally (audited refreshed `gate/logs/` and verified 0 comment-stripped Lean code diffs vs v1).
- Did not re-run live external schema validators against `lean/formalization.yaml` (audited `lean/formalization.yaml` directly against the v0.4/Palomar rules and verified its SHA-256 against `gate/logs/formalization_validation.txt`).
