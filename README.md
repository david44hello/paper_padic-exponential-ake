# One Algorithm Decides p-Adic Exponential Fields Across All Primes

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 14, 2026; This version: December 17, 2026)  
**Zenodo (latest version):** https://doi.org/10.5281/zenodo.25227657  
**Hexagon:** https://hexagonmath.org/2612.02298  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_padic-exponential-ake/tree/v2/lean

## Abstract

We establish the Exponential Ax–Kochen–Ershov Transfer Principle and resolve the first-order decidability of $`p`$-adic exponential fields on their full convergence disks, locally at every prime and uniformly across all primes. For every prime $`p`$ and every finite extension $`K/\mathbb{Q}_p`$, we prove decidability of $`(K, +, -, \cdot, 0, 1, \exp_p|_{\mathcal{D}_K}, \log_p|_{1+\mathfrak{m}_K})`$ (uniformly in $`p`$ for $`\mathbb{Q}_p`$), and effective model-completeness and decidability of $`(\mathbb{C}_p, +, -, \cdot, 0, 1, \mathcal{O}_{\mathbb{C}_p}, \exp_p|_{\mathcal{D}_p})`$ on its full maximal open convergence disk. Introducing the uniform Gevrey separated Weierstrass system $`\mathcal{G}`$ over $`(\mathbb{Q}, \{0\})`$ with Hironaka–Grauert weighted division and Denef–Pas relative quantifier elimination, we prove that $`\prod_{p \ge 3} (\mathbb{Q}_p, +, \cdot, \exp_p|_{\mathfrak{m}})/\mathcal{U} \equiv (\mathbb{F}_{\mathcal{U}}((t)), +, \cdot, \exp|_{\mathfrak{m}})`$. Using a computable strictly convergent Gevrey system and Ax's differential Schanuel theorem, we prove effective decidability of $`k((t))_{\exp}`$ for every decidable characteristic-$`0`$ field $`k`$, the asymptotic $`p`$-adic exponential theory, and uniform decidability across all primes $`p`$ with explicit thresholds $`P(\varphi)`$. The deduction of the main theorems from the stated analytic and logical inputs is verified in Lean.

## Contents (`v2`)

- `goel_exponential_ake_padic_v2.pdf` — Complete manuscript (`v2`, 34 pages).
- `goel_exponential_ake_padic_v2.tex` — Standalone public LaTeX source (including all TikZ figures; compiles cleanly with standard `pdflatex`).
- `lean/` — Lean 4 formalization companion (`ExponentialAKE`, Lean and Mathlib `v4.35.0`), claim map (`CLAIM_MAP.tsv`), guided tour (`WHAT_TO_READ.md`), and audit notes.
- `comparator/` — `lake comparator` challenge harness (`Challenge.lean`, `comparator.json`) checking the 10 frozen statement signatures against the proof library (`nanoda 0.4.32`).
- `SHA256SUMS` — SHA-256 manifest of the repository files.

The initial `v1.12` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_padic-exponential-ake/tree/v1).

## Lean 4 Verification Scope

The deduction of the main theorems from their stated inputs, together with several elementary steps of the proofs, is formalized in Lean 4 (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). The coefficient bounds behind $`\exp \in \mathcal{G}_{0,1}`$ and Lemmas 5.2–5.3, the Hironaka–Grauert weights and contraction estimate of Theorem 5.4, the threshold arithmetic and unit factorization of Proposition 7.2, the scaling and binomial valuation steps of Lemma 2.1, and the adjugate and Nakayama identities of Lemma 2.4 are formalized unconditionally. The division statements of Theorems 5.4 and 5.5(1), the zero test of Theorem 7.3, and the decision procedures and transfer statements of Theorems 1–5 are derived from explicitly stated hypotheses. Only Theorems 1, 2 and 5(2) use the $`p`$-adic Schanuel bound. The analytic constructions and the ultraproduct and automorphism constructions remain outside the formalization. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the theorem-by-theorem mapping and verification instructions.

## License

- **Manuscript and LaTeX source** (`goel_exponential_ake_padic_v2.pdf`, `goel_exponential_ake_padic_v2.tex`): All rights reserved. © 2026 Dave Goel.
- **Lean 4 formalization and comparator harness** (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).
