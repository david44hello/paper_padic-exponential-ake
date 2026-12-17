# `ExponentialAKE` — Lean 4 Package (`lean/`)

Lean 4 (`leanprover/lean4:v4.35.0`) + Mathlib (`v4.35.0`, `module` mode) formalization package for:

> **Dave Goel**, *One Algorithm Decides p-Adic Exponential Fields Across All Primes*.

## Build, Axiom Audit, and Kernel Replay

From this `lean/` directory:

```bash
# 1. Verify frozen statement manifest (run from repo root)
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)

# 2. Build the full proof library (0 errors, 0 warnings)
lake build ExponentialAKE

# 3. Print axiom dependencies for all 10 headline declarations + 5 consistency witnesses
lake env lean PrintAxioms.lean

# 4. Replay all 13 compiled modules in Lean's external kernel checker
LEAN_NUM_THREADS=2 lake env leanchecker --verbose ExponentialAKE
```

### Memory Note for `leanchecker`
Replaying all 13 modules against Mathlib `v4.35.0` with `LEAN_NUM_THREADS=2` uses ~`9.5 GiB` peak RSS (`9,956,608` KB) and finishes in ~`42s`. On machines with less RAM, pass `LEAN_NUM_THREADS=1` or replay modules individually (`lake env leanchecker --verbose ExponentialAKE.GevreySystem`, etc.).

## Files in This Directory

- `ExponentialAKE/Core.lean` — Frozen shared concrete definitions and typed interfaces
- `ExponentialAKE/GevreySystem.lean` — Target 1 (Section 5: Def. 5.1, `exp ∈ 𝒢_{0,1}`, Lemmas 5.2–5.3)
- `ExponentialAKE/HironakaGevrey.lean` — Target 2 (Section 5: Thms. 5.4 & 5.5(1))
- `ExponentialAKE/EffectiveWExp.lean` — Target 3 (Section 7: Prop. 7.2 & Thm. 7.3)
- `ExponentialAKE/Theorem3_ExponentialAKE.lean` — Target 4 (Section 6: Thm. 6.1 consequence & Thm. 3(1)–(2))
- `ExponentialAKE/Theorem4_5LargePrime.lean` — Target 5 (Sections 7–8: Thm. 4(1)–(3) & Thm. 5(1))
- `ExponentialAKE/DiskInterdefinability.lean` — Target 6 (Section 2: Lemma 2.1(1)–(3))
- `ExponentialAKE/LocalAlgebraAdjugate.lean` — Target 7 (Section 2: Lemmas 2.2 & 2.4(1)–(2))
- `ExponentialAKE/Theorem1_LocalPadic.lean` — Target 8 (Section 3: Theorem 1)
- `ExponentialAKE/Theorem2_CpFullDisk.lean` — Target 9 (Section 4: Theorem 2)
- `ExponentialAKE/Theorem5_UniformAllPrimes.lean` — Target 10 (Section 8: Theorem 5(2) wired to Theorem 5(1))
- `ExponentialAKE/ConsistencyWitnesses.lean` — Sample joint `Nonempty` consistency witnesses for all abstract interfaces
- `ExponentialAKE.lean` — Root umbrella re-export module (zero theorem declarations)
- `PrintAxioms.lean` — `#print axioms` verification script
- `CLAIM_MAP.tsv` — Frozen 1-to-1 claim map with explicit scope boundaries
- `FROZEN_STATEMENTS_SHA256SUMS` — 6-file frozen statement SHA-256 manifest
- `WHAT_TO_READ.md`, `AUDIT_NOTES.md`, `AUDIT.md` — Guided documentation and recorded verification log
