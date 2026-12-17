# Formalization Audit — `ExponentialAKE`

Machine-verified audit of the **10 statement-locked headline declarations** accompanying Dave Goel, *One Algorithm Decides p-Adic Exponential Fields Across All Primes* (December 2026), in Lean 4 (`leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, `module` mode).

## Verification Summary

- **Library build (`lake build ExponentialAKE`):** `9060/9060` jobs passed; **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, **0 `set_option`**, **0 custom `instance`**.
- **Axiom check (`lake env lean PrintAxioms.lean`):** All **10/10** headline declarations and all **5/5** joint consistency witnesses depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Kernel replay (`LEAN_NUM_THREADS=2 lake env leanchecker --verbose ExponentialAKE`):** All **13/13** library modules replayed and accepted (exit `0`, elapsed `42.00s`, peak RSS `9,956,608` KB / `~9.5 GiB`).
- **Statement comparator (`lake --no-cache comparator --config=comparator.json`):** `Lean default kernel accepts the solution` — `Your solution is okay!` across all **10/10** declarations in `comparator/Challenge.lean`.
- **Frozen statement manifest (`sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS`):** `6/6 OK` (manifest SHA-256 `2951083491309d37fdd306698f484613c74f27723144ccaef578bb8f033fc81f`).

## Headline Declarations (10/10 Verified)

| # | Paper Claim | Lean Declaration | Module | Lines | `[OAI382]`-Free? | Axioms |
|---:|---|---|---|---:|:---:|---|
| 1 | Sec. 5: Def. 5.1, `exp ∈ 𝒢_{0,1}`, Lemmas 5.2–5.3 | `ExponentialAKE.target1_gevrey_system_and_convergence` | `lean/ExponentialAKE/GevreySystem.lean` | 335 | **Yes** | `[propext, Classical.choice, Quot.sound]` |
| 2 | Sec. 5: Thms. 5.4 & 5.5(1) Hironaka–Grauert | `ExponentialAKE.target2_hironaka_grauert_and_noetherian` | `lean/ExponentialAKE/HironakaGevrey.lean` | 1039 | **Yes** | `[propext, Classical.choice, Quot.sound]` |
| 3 | Sec. 7: Prop. 7.2 & Thm. 7.3 zero-testing | `ExponentialAKE.target3_effective_wexp_and_zero_testing` | `lean/ExponentialAKE/EffectiveWExp.lean` | 144 | **Yes** | `[propext, Classical.choice, Quot.sound]` |
| 4 | Sec. 6: Thm. 6.1 consequence & Thm. 3(1)–(2) AKE | `ExponentialAKE.target4_thm3_exponential_ake_and_pas_qe` | `lean/ExponentialAKE/Theorem3_ExponentialAKE.lean` | 128 | **Yes** | `[propext, Classical.choice, Quot.sound]` |
| 5 | Secs. 7–8: Thm. 4(1)–(3) & Thm. 5(1) `(8.1)` | `ExponentialAKE.target5_thm4_and_thm5_large_prime_transfer` | `lean/ExponentialAKE/Theorem4_5LargePrime.lean` | 219 | **Yes** | `[propext, Classical.choice, Quot.sound]` |
| 6 | Sec. 2: Lem. 2.1(1)–(3) torsion-free disks | `ExponentialAKE.target6_lem21_torsion_free_disk_interdefinability` | `lean/ExponentialAKE/DiskInterdefinability.lean` | 511 | **Yes** | `[propext, Classical.choice, Quot.sound]` |
| 7 | Sec. 2: Lem. 2.2 tower & Lem. 2.4(1)–(2) adjugate/Nakayama | `ExponentialAKE.target7_lem22_and_lem24_tower_adjugate_nakayama` | `lean/ExponentialAKE/LocalAlgebraAdjugate.lean` | 225 | **Yes** | `[propext, Classical.choice, Quot.sound]` |
| 8 | Sec. 3: Thm. 1 local `p`-adic decidability | `ExponentialAKE.target8_thm1_local_padic_decidability` | `lean/ExponentialAKE/Theorem1_LocalPadic.lean` | 398 | Uses `[OAI382]` | `[propext, Classical.choice, Quot.sound]` |
| 9 | Sec. 4: Thm. 2 `ℂ_p` full-disk & subdisk decidability | `ExponentialAKE.target9_thm2_cp_full_disk_decidability` | `lean/ExponentialAKE/Theorem2_CpFullDisk.lean` | 132 | Uses `[OAI382]` | `[propext, Classical.choice, Quot.sound]` |
| 10 | Sec. 8: Thm. 5(2) uniform all-primes decidability | `ExponentialAKE.target10_thm5_uniform_all_primes_decidability` | `lean/ExponentialAKE/Theorem5_UniformAllPrimes.lean` | 456 | Uses `[OAI382]` | `[propext, Classical.choice, Quot.sound]` |

Shared definitions and typed interfaces live in `lean/ExponentialAKE/Core.lean` (856 lines); sample joint consistency witnesses live in `lean/ExponentialAKE/ConsistencyWitnesses.lean` (490 lines); the root importer is `lean/ExponentialAKE.lean` (15 lines). Total solution library size: **4,948 lines** across 13 Lean files (`lean/PrintAxioms.lean`: 20 lines; `comparator/Challenge.lean`: 393 lines with exactly 10 intentional statement-template `sorry`s; total across all 15 `.lean` files: **5,361 lines**).

## Exact `#print axioms` Output

```text
'ExponentialAKE.target1_gevrey_system_and_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target2_hironaka_grauert_and_noetherian' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target3_effective_wexp_and_zero_testing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target4_thm3_exponential_ake_and_pas_qe' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target5_thm4_and_thm5_large_prime_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target6_lem21_torsion_free_disk_interdefinability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ExponentialAKE.target7_lem22_and_lem24_tower_adjugate_nakayama' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ExponentialAKE.target8_thm1_local_padic_decidability' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target9_thm2_cp_full_disk_decidability' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target10_thm5_uniform_all_primes_decidability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ExponentialAKE.formalSeriesAlgebra_zero_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target3_consistency_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.target4_consistency_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.targets6_7_sample_consistency_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExponentialAKE.targets5_7_8_9_10_joint_consistency_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Exact `leanchecker --verbose ExponentialAKE` Output

```text
replaying ExponentialAKE.Core
replaying ExponentialAKE.Theorem3_ExponentialAKE
replaying ExponentialAKE.EffectiveWExp
replaying ExponentialAKE.GevreySystem
replaying ExponentialAKE.HironakaGevrey
replaying ExponentialAKE.Theorem4_5LargePrime
replaying ExponentialAKE.Theorem1_LocalPadic
replaying ExponentialAKE.DiskInterdefinability
replaying ExponentialAKE.LocalAlgebraAdjugate
replaying ExponentialAKE.Theorem2_CpFullDisk
replaying ExponentialAKE.Theorem5_UniformAllPrimes
replaying ExponentialAKE.ConsistencyWitnesses
replaying ExponentialAKE
```

## Exact Lake Comparator Verdict

```text
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
