# Audit Notes — `ExponentialAKE`

## 1. Statement-Lock Methodology

All 10 headline declarations in `comparator/Challenge.lean`, the concrete definitions and typed interfaces in `lean/ExponentialAKE/Core.lean`, the comparator manifest `comparator/comparator.json`, both Lakefiles (`lean/lakefile.toml`, `comparator/lakefile.toml`), and the claim map (`lean/CLAIM_MAP.tsv`) are pinned by exact SHA-256 checksums in `lean/FROZEN_STATEMENTS_SHA256SUMS`.

Lake Comparator compares the exact **declaration types** of all 10 `ExponentialAKE.target*` theorems between `Challenge.lean` and the solution library `ExponentialAKE` under Lean's kernel, permitting only `["propext", "Classical.choice", "Quot.sound"]`.

## 2. Structural Guarantees

1. **Genuine Computability:** Every decidability and effective-extraction statement uses Mathlib's `Computable`, `Computable₂`, `ComputablePred`, and `REPred` (`Mathlib.Computability.Partrec` and `Mathlib.Computability.RE`) on `Primcodable` (`ℕ`, `ℕ × ℕ`) codes, combined via Post's theorem (`ComputablePred.computable_iff_re_compl_re'`) and total unbounded search (`Computable.find`). No classical `DecidablePred` or truth-oracle shortcuts are used.
2. **Strict `[OAI382]` Independence:** Targets 1–7 (including Theorems 3, 4, and Theorem 5(1) large-prime transfer `(8.1)`) take zero `PadicSchanuelInterface` parameter at the Lean type level. Only Targets 8–10 (Theorems 1, 2, and Theorem 5(2)) depend on `PadicSchanuelInterface`.
3. **Sample Joint Consistency:** `lean/ExponentialAKE/ConsistencyWitnesses.lean` mechanically proves sample `Nonempty` witnesses for every interface structure and combined hypothesis tuple (including `FormalSeriesAlgebraInterface 0 0` with actual rational multiplication/division, nonempty `DenefPasAKEInterface.Model`, and the full Target 10 tuple with both agreement fields `hQpAgree` and `hZpAgree`).
4. **Hygiene:** Every `.lean` file carries the Apache-2.0 header on line 1 and Lean `v4.35.0` `module` header on line 2, with `0` warnings, `0` `sorry`/`admit`/`native_decide`/`set_option`/custom `instance`/custom `axiom` outside the 10 intentional `Challenge.lean` placeholders.

## 3. Scope Boundaries

Exact boundaries between unconditional Lean proofs, interface-based reductions, and analytic/geometric constructions remaining in the paper are documented row-by-row in `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md`.
