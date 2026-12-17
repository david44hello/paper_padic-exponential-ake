# Comparator Verification — `ExponentialAKE`

This directory contains the frozen theorem-statement challenge file (`Challenge.lean`), comparator specification (`comparator.json`), and comparator Lakefile (`lakefile.toml`) for `ExponentialAKE`.

## Contents

- `Challenge.lean` — Exact frozen statements of all 10 headline declarations (`ExponentialAKE.target*`), importing `ExponentialAKE.Core`.
- `comparator.json` — Lists all 10 verified theorem names and restricts permitted axioms to `["propext", "Classical.choice", "Quot.sound"]`.
- `lakefile.toml` — Builds both `ExponentialAKE` and `Challenge` under package name `exponential_ake_padic` against Mathlib `v4.35.0`.

All three files are covered by `lean/FROZEN_STATEMENTS_SHA256SUMS`.

## Intentional `Challenge.lean` Placeholders

`Challenge.lean` contains exactly **10 intentional `sorry` placeholders** — one for each frozen theorem statement checked by `comparator.json`:

1. `ExponentialAKE.target1_gevrey_system_and_convergence`
2. `ExponentialAKE.target2_hironaka_grauert_and_noetherian`
3. `ExponentialAKE.target3_effective_wexp_and_zero_testing`
4. `ExponentialAKE.target4_thm3_exponential_ake_and_pas_qe`
5. `ExponentialAKE.target5_thm4_and_thm5_large_prime_transfer`
6. `ExponentialAKE.target6_lem21_torsion_free_disk_interdefinability`
7. `ExponentialAKE.target7_lem22_and_lem24_tower_adjugate_nakayama`
8. `ExponentialAKE.target8_thm1_local_padic_decidability`
9. `ExponentialAKE.target9_thm2_cp_full_disk_decidability`
10. `ExponentialAKE.target10_thm5_uniform_all_primes_decidability`

These placeholders exist solely in `Challenge.lean` as frozen statement templates. The solution library (`lean/ExponentialAKE/**`) contains zero `sorry`s. Lake Comparator checks that each solution proves the corresponding Challenge statement with a definitionally equal type and only the permitted standard axioms.

## Running Comparator (Clean Staged Workspace)

Run the following commands from the repository root to stage a clean combined workspace in a temporary directory (copying only the `lean/` sources without `.lake`, then overlaying `comparator/`), leaving the repository checkout untouched:

```bash
STAGE="$(mktemp -d)"
cp -a lean/ExponentialAKE lean/ExponentialAKE.lean lean/lean-toolchain lean/lake-manifest.json "$STAGE/"
cp -a comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$STAGE/"
(
  cd "$STAGE"
  lake build Challenge ExponentialAKE
  lake --no-cache comparator --config=comparator.json
)
```

All 10 headline theorems must pass with zero custom axioms.
