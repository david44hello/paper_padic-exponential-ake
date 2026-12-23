# One Algorithm Decides p-Adic Exponential Fields Across All Primes

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/HWMGM.RTPFQ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25560747  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25227657  
**Hexagon:** https://hexagonmath.org/2612.02298  

## Abstract

We establish the Exponential Ax–Kochen–Ershov Transfer Principle and resolve the first-order decidability of $`p`$-adic exponential fields on their full convergence disks, locally at every prime and uniformly across all primes. For every prime $`p`$ and every finite extension $`K/\mathbb{Q}_p`$, we prove decidability of $`(K, +, -, \cdot, 0, 1, \exp_p|_{\mathcal{D}_K}, \log_p|_{1+\mathfrak{m}_K})`$ (uniformly in $`p`$ for $`\mathbb{Q}_p`$), and effective model-completeness and decidability of $`(\mathbb{C}_p, +, -, \cdot, 0, 1, \mathcal{O}_{\mathbb{C}_p}, \exp_p|_{\mathcal{D}_p})`$ on its full maximal open convergence disk. Introducing the uniform Gevrey separated Weierstrass system $`\mathcal{G}`$ over $`(\mathbb{Q}, \{0\})`$ with Hironaka–Grauert weighted division and Denef–Pas relative quantifier elimination, we prove that $`\prod_{p \ge 3} (\mathbb{Q}_p, +, \cdot, \exp_p|_{\mathfrak{m}})/\mathcal{U} \equiv (\mathbb{F}_{\mathcal{U}}((t)), +, \cdot, \exp|_{\mathfrak{m}})`$. Using a computable strictly convergent Gevrey system and Ax's differential Schanuel theorem, we prove effective decidability of $`k((t))_{\exp}`$ for every decidable characteristic-$`0`$ field $`k`$, the asymptotic $`p`$-adic exponential theory, and uniform decidability across all primes $`p`$ with explicit thresholds $`P(\varphi)`$.

## Contents (`v3`)

- `paper/padic_exponential_ake_v3.pdf` — Complete manuscript (`v3`, 34 pages).
- `paper/padic_exponential_ake_v3.tex` — Standalone public LaTeX source (including all TikZ figures; compiles cleanly with standard `pdflatex`).
- `lean/`, `comparator/` — Lean 4 formalization companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_padic-exponential-ake/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_padic-exponential-ake/tree/v1) and [`v2`](https://github.com/david44hello/paper_padic-exponential-ake/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_padic-exponential-ake/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 1 of 10 checked statements is proved unconditionally (the Gevrey membership of exp, weighted ultrametric norm, and prime-threshold bounds of Definition 5.1 and Lemmas 5.2–5.3), and 9 (the Hironaka–Grauert division and ideal-membership deductions of Theorems 5.4 and 5.5 part 1, the effective zero-testing of Proposition 7.2 and Theorem 7.3, the Exponential AKE transfer of Theorem 3, the large-prime transfer and decidability of Theorems 4 and 5 part 1, the disk interdefinability and Krasner-tower, adjugate, and Nakayama deductions of Lemmas 2.1, 2.2, and 2.4 (which also contain unconditional order, weight, unit-factorization, scaling, adjugate, and localized Nakayama clauses), and the local, C_p, and uniform decidability deductions of Theorems 1, 2, and 5 part 2) are proved from typed formal-series, Weierstrass-extension, model-theory, ultraproduct, valuation-disk, Krasner-tower, and decision-system interfaces encoding cited results of Ax (Ax, 1968, 1971), Cluckers–Lipshitz, Mariaule (Mariaule, 2013, 2017), and (for Theorems 1, 2, and 5 part 2 only) the p-adic Schanuel bound (OpenAI, 2026), together with unformalized own analytic and logical steps of this paper including the sentence-level consequence of Theorem 6.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional analytic, Weierstrass, Noetherianity, faithful-flatness, implicit-function, ultraproduct, automorphism, and full decidability constructions of Theorems 1–5, 5.4–5.5, 6.1, and 7.3 are not formalized as stated.

## License

- **Manuscript and LaTeX source** (`paper/padic_exponential_ake_v3.pdf`, `paper/padic_exponential_ake_v3.tex`): All rights reserved. © 2026 Dave Goel.
- **Lean 4 formalization and comparator harness** (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:15:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
