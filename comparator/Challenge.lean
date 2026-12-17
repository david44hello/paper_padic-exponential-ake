/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Frozen Statement Challenge for `ExponentialAKE`

Exact theorem statements for all 10 headline declarations checked by Lake Comparator
(`comparator.json`). Declarations 1–7 (including Theorems 3, 4, and Theorem 5(1) large-prime
transfer) take **zero** `PadicSchanuelInterface` (`[OAI382]`) parameter; only declarations 8–10
(Theorems 1, 2, and Theorem 5(2) uniform-all-primes branch) depend on `PadicSchanuelInterface`.
All decidability and algorithm claims use genuine Mathlib `Computable` / `ComputablePred` / `REPred`
on `Primcodable` (`ℕ`, `ℕ × ℕ`) codes.
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators Matrix Polynomial

/-! ### 1. Section 5 — Uniform Gevrey Separated Power Series `𝒢_{m,n}` (Unconditional) -/

/-- **Section 5 (`GevreySystem`, Def. 5.1, Lemmas 5.2–5.3 — Unconditional):**
1. The exponential series `exp(ρ_1) = ∑ ρ_1^k / k!` lies in `𝒢_{0,1}` with exact parameters
   `B = 0, C = 1, S = ∅` (derived directly from Legendre's identity `v_p(k!) = (k - s_p(k))/(p-1)`);
2. Lemma 5.2(1): every `f ∈ 𝒢_{m,n}` with parameters `(B, C, S)` satisfies the weighted
   ultrametric norm bound `‖f‖_{p, η, K} ≤ p^{B (max_i η_i) / (p - 1)}` for every prime `p ∉ S`
   whenever `min_j K_j ≥ C + B max_i η_i`;
3. Lemma 5.2(2): conversely, any formal series `f ∈ ℚ[ξ][[ρ]]` satisfying
   `‖f‖_{p, η, K} ≤ p^{M / (p - 1)}` for all primes `p ∉ S` (with positive `η, K`, `M ≥ 0`)
   belongs to `𝒢_{m,n}` (via Euclid's infinitude of primes);
4. Lemma 5.3: for every `f ∈ 𝒢_{m,n}` with parameters `(B, C, S)` and every prime
   `p > gevreyPrimeThreshold C S`, all `ν = 0` coefficients are `p`-integral (`v_p ≥ 0`) and all
   `|ν| ≥ 1` terms satisfy `v_p(c_{μ,ν}) + |ν| ≥ |ν| · (1 - C/(p - 1)) > 0`. -/
theorem target1_gevrey_system_and_convergence :
    IsUniformGevrey expSeries 0 1 ∅ ∧
    (∀ {m n : ℕ} (f : FormalMixedSeries m n) (B C : ℝ) (S : Finset ℕ)
      (η : Fin m → ℝ) (K : Fin n → ℝ) (ηMax : ℝ),
      IsUniformGevrey f B C S →
      (∀ i, 0 < η i) → (∀ j, 0 < K j) →
      0 ≤ ηMax → (∀ i, η i ≤ ηMax) → (∀ j, C + B * ηMax ≤ K j) →
      ∀ p, Nat.Prime p → p ∉ S → WeightedNormLe f p η K (B * ηMax)) ∧
    (∀ {m n : ℕ} (f : FormalMixedSeries m n) (S : Finset ℕ)
      (η : Fin m → ℝ) (K : Fin n → ℝ) (M : ℝ),
      (∀ i, 0 < η i) → (∀ j, 0 < K j) → 0 ≤ M →
      (∀ p, Nat.Prime p → p ∉ S → WeightedNormLe f p η K M) →
      InGevreyRing f) ∧
    (∀ {m n : ℕ} (f : FormalMixedSeries m n) (B C : ℝ) (S : Finset ℕ),
      IsUniformGevrey f B C S →
      ∀ p, Nat.Prime p → gevreyPrimeThreshold C S < p →
        (∀ μ ν, f.coeff μ ν ≠ 0 → multiDeg ν = 0 → 0 ≤ padicValRat p (f.coeff μ ν)) ∧
        (0 < 1 - C / ((p : ℝ) - 1) ∧
          ∀ μ ν, f.coeff μ ν ≠ 0 → 1 ≤ multiDeg ν →
            (multiDeg ν : ℝ) * (1 - C / ((p : ℝ) - 1)) ≤
              (padicValRat p (f.coeff μ ν) : ℝ) + (multiDeg ν : ℝ))) := by
  sorry

/-! ### 2. Section 5 — Hironaka–Grauert Weighted Division & Ideal Remainder Vanishing -/

/-- **Section 5 (`HironakaGevrey`, Theorems 5.4 & 5.5(1) — Independent of `[OAI382]`):**
1. Exact mixed monomial order `mixedOrderLt` is irreflexive, transitive, and trichotomous, and
   every nonzero `f ∈ FormalMixedSeries m n` has a unique `mixedOrderLt`-minimal initial monomial;
2. Unconditional Hironaka–Grauert weight construction: for any finite family `f_1, ..., f_r ∈ 𝒢_{m,n}`
   with initial monomials `inits`, there exist positive weights `(η', K')`, a finite prime set
   `S' ⊇ S` (excluding all primes dividing leading numerators/denominators), and a uniform strict
   gap `δ > 0` such that `C ≤ K'_b`, `C + B η'_a ≤ K'_b`, `v_p(c_i) = 0`, and every non-initial
   term contracts by `p^{-δ/(p-1)} < 1` for every prime `p ∉ S'`;
3. Theorem 5.4: given a norm-controlled `FormalSeriesAlgebraInterface m n`, for any
   `g, f_1, ..., f_r ∈ 𝒢_{m,n}` with `f_i ≠ 0`, the Hironaka quotients `h_i` and remainder `R`
   belong to `𝒢_{m,n}`;
4. Theorem 5.5(1) remainder-vanishing step: if every admissible remainder supported in `Δ_0`
   vanishes, then `g = ∑ h_i f_i` with `h_i ∈ 𝒢_{m,n}`. -/
theorem target2_hironaka_grauert_and_noetherian :
    (∀ {m n : ℕ} (x y z : (Fin m → ℕ) × (Fin n → ℕ)),
      ¬ mixedOrderLt x x ∧
      (mixedOrderLt x y → mixedOrderLt y z → mixedOrderLt x z) ∧
      (mixedOrderLt x y ∨ x = y ∨ mixedOrderLt y x)) ∧
    (∀ {m n : ℕ} (f : FormalMixedSeries m n),
      (∃ μ ν, f.coeff μ ν ≠ 0) → ∃! init, IsInitialMono f init) ∧
    (∀ {m n r : ℕ} (fs : Fin r → FormalMixedSeries m n)
      (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ))
      (B C : ℝ) (S : Finset ℕ),
      (∀ i, IsUniformGevrey (fs i) B C S) →
      (∀ i, IsInitialMono (fs i) (inits i)) →
      ∃ (η' : Fin m → ℝ) (K' : Fin n → ℝ) (S' : Finset ℕ) (δ : ℝ),
        (∀ a, 0 < η' a) ∧ (∀ b, 0 < K' b) ∧ 0 < δ ∧ S ⊆ S' ∧
        (∀ b, C ≤ K' b) ∧ (∀ a b, C + B * η' a ≤ K' b) ∧
        (∀ p, Nat.Prime p → p ∉ S' → ∀ i,
          padicValRat p ((fs i).coeff (inits i).1 (inits i).2) = 0) ∧
        (∀ p, Nat.Prime p → p ∉ S' → ∀ i μ ν,
          (fs i).coeff μ ν ≠ 0 → (μ, ν) ≠ inits i →
          weightedTermNorm p η' K' μ ν ((fs i).coeff μ ν) ≤
            (p : ℝ) ^ (-δ / ((p : ℝ) - 1)) *
              weightedTermNorm p η' K' (inits i).1 (inits i).2
                ((fs i).coeff (inits i).1 (inits i).2))) ∧
    (∀ {m n r : ℕ} (alg : FormalSeriesAlgebraInterface m n)
      (g : FormalMixedSeries m n) (fs : Fin r → FormalMixedSeries m n)
      (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ)),
      InGevreyRing g → (∀ i, InGevreyRing (fs i)) → (∀ i, IsInitialMono (fs i) (inits i)) →
      ∃ (hs : Fin r → FormalMixedSeries m n) (R : FormalMixedSeries m n),
        (∀ i, InGevreyRing (hs i)) ∧ InGevreyRing R ∧
        (∀ μ ν, g.coeff μ ν =
          (∑ i : Fin r, (alg.mul (hs i) (fs i)).coeff μ ν) + R.coeff μ ν) ∧
        (∀ i μ ν, (hs i).coeff μ ν ≠ 0 →
          inHironakaCone inits i (fun a => μ a + (inits i).1 a, fun b => ν b + (inits i).2 b)) ∧
        (∀ μ ν, R.coeff μ ν ≠ 0 → inRemainderCone inits (μ, ν))) ∧
    (∀ {m n r : ℕ} (alg : FormalSeriesAlgebraInterface m n)
      (g : FormalMixedSeries m n) (fs : Fin r → FormalMixedSeries m n)
      (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ)),
      InGevreyRing g → (∀ i, InGevreyRing (fs i)) → (∀ i, IsInitialMono (fs i) (inits i)) →
      (∀ (R : FormalMixedSeries m n),
        (∃ hs : Fin r → FormalMixedSeries m n,
          ∀ μ ν, g.coeff μ ν = (∑ i, (alg.mul (hs i) (fs i)).coeff μ ν) + R.coeff μ ν) →
        (∀ μ ν, R.coeff μ ν ≠ 0 → inRemainderCone inits (μ, ν)) →
        ∀ μ ν, R.coeff μ ν = 0) →
      ∃ hs : Fin r → FormalMixedSeries m n,
        (∀ i, InGevreyRing (hs i)) ∧
        ∀ μ ν, g.coeff μ ν = ∑ i : Fin r, (alg.mul (hs i) (fs i)).coeff μ ν) := by
  sorry

/-! ### 3. Section 7 — Effective `𝒲_exp` Bounds, Ring Factorization, & Theorem 7.3 Zero-Testing -/

/-- **Section 7 (`EffectiveWExp`, Prop. 7.2 & Thm 7.3 — Independent of `[OAI382]`):**
1. Proposition 7.2(1) arithmetic on annotated `SynTree` expressions: `2 ≤ synTreeThreshold τ`,
   every annotated prime in `(synTreeBounds τ).2.2` is `≤ synTreeThreshold τ`, and
   `(synTreeBounds τ).2.1 < synTreeThreshold τ`; for `expXi i`, `synTreeBounds = (1, 1, ∅)` and
   `synTreeThreshold = 2`;
2. Proposition 7.2(3) unconditional ring factorization: in any commutative ring `R` where
   `1 + t * a` is a unit for every `a`, every element `1 + t * a + ∑ ρ_i b_i` factors as
   `u * (1 + ∑ ρ_i b'_i)` with `u ∈ Rˣ` (the algebraic core of `J ⊆ Jac(S⁻¹ R)`);
3. Proposition 7.2(3) (`[CL17]` interface): unique coordinate-injection-compatible separated
   expansion `∃! S, cl17.IsExtension M S` with `cl17.isHenselianSep` and `cl17.isCoordInjCompatSep`;
4. Theorem 7.3(2): genuine `ComputablePred zsys.isZeroTree` via Semi-algorithm A + Semi-algorithm B
   over `DiffAxSchanuelInterface` (`[Ax71, Thm 3]` nonzero exponential specialization) + Post's theorem. -/
theorem target3_effective_wexp_and_zero_testing
    (cl17 : CL17SeparatedExtensionInterface)
    (axDiff : DiffAxSchanuelInterface)
    (zsys : WExpZeroTestSystem axDiff) :
    (∀ τ : SynTree,
      2 ≤ synTreeThreshold τ ∧
      (∀ p ∈ (synTreeBounds τ).2.2, p ≤ synTreeThreshold τ) ∧
      (synTreeBounds τ).2.1 < synTreeThreshold τ) ∧
    (∀ i : ℕ, synTreeBounds (.expXi i) = (1, 1, ∅) ∧ synTreeThreshold (.expXi i) = 2) ∧
    (∀ {R : Type} [CommRing R] {n : ℕ} (t : R) (ρ : Fin n → R),
      (∀ a : R, IsUnit (1 + t * a)) →
      ∀ (a : R) (b : Fin n → R),
        ∃ (u : R) (b' : Fin n → R),
          IsUnit u ∧ 1 + t * a + ∑ i : Fin n, ρ i * b i = u * (1 + ∑ i : Fin n, ρ i * b' i)) ∧
    (∀ M, cl17.isHenselianStrict M → cl17.isCoordInjCompatStrict M →
      (∃! S, cl17.IsExtension M S) ∧
      cl17.isHenselianSep (cl17.expand M) ∧ cl17.isCoordInjCompatSep (cl17.expand M)) ∧
    ComputablePred zsys.isZeroTree := by
  sorry

/-! ### 4. Section 6 — Theorem 6.1 Sentence Consequence & Theorem 3(1)–(2) Exponential AKE -/

/-- **Section 6 (`Theorem3_ExponentialAKE`, Thm 6.1 consequence & Thm 3(1)–(2) — Independent of `[OAI382]`):**
1. Pure `RF`/`VG` finite Boolean-combination invariance under elementary equivalence of residue
   fields and arbitrary value groups;
2. Theorem 3(1) (Canonical Exponential AKE for arbitrary value groups, derived from `ake.qe_sound`
   + `ake.satLift` across the admissible model family `ake.Model`, never assumed):
   `(K ≡_{ℒ_𝒢} L) ↔ (k_K ≡ k_L ∧ Γ_K ≡ Γ_L)`, and hence `k_K ≡ k_L ∧ Γ_K ≡ Γ_L → K ≡_{ℒ_exp} L`;
3. Theorem 3(2) (Asymptotic `p`-adic ultraproduct transfer in `ℒ_exp` AND uniformizer-scaled `ℒ_E`):
   for every `u : U`, both `ℒ_exp` and `ℒ_E` (via continuous automorphism `Φ_ϖ` and `∀ ϖ (v(ϖ)=1 → θ(ϖ))`)
   transfer identically between `ultraQp u` and `laurentFu u`. -/
theorem target4_thm3_exponential_ake_and_pas_qe
    (lang : ExpLanguageCoding)
    (ake : DenefPasAKEInterface lang)
    {U : Type} (ultra : UltraproductTransferData lang ake U) :
    (∀ (satRF1 satVG1 satRF2 satVG2 : ℕ → Prop),
      (∀ ψ, satRF1 ψ ↔ satRF2 ψ) → (∀ χ, satVG1 χ ↔ satVG2 χ) →
      ∀ b : PureRFVGBool, evalPureRFVGBool satRF1 satVG1 b ↔ evalPureRFVGBool satRF2 satVG2 b) ∧
    (∀ K L : ake.Model,
      ((∀ φ, (ake.struct K).satG φ ↔ (ake.struct L).satG φ) ↔
        ((∀ ψ, (ake.struct K).satRF ψ ↔ (ake.struct L).satRF ψ) ∧
         (∀ χ, (ake.struct K).satVG χ ↔ (ake.struct L).satVG χ))) ∧
      (((∀ ψ, (ake.struct K).satRF ψ ↔ (ake.struct L).satRF ψ) ∧
        (∀ χ, (ake.struct K).satVG χ ↔ (ake.struct L).satVG χ)) →
        ∀ φ, (ake.struct K).satExp φ ↔ (ake.struct L).satExp φ)) ∧
    (∀ u : U,
      (∀ φ, (ake.struct (ultra.ultraQp u)).satExp φ ↔ (ake.struct (ultra.laurentFu u)).satExp φ) ∧
      (∀ θ, ultra.satLE_ultraQp u θ ↔ ultra.satLE_laurentFu u θ)) := by
  sorry

/-! ### 5. Sections 7–8 — Theorem 4(1)–(3) & Theorem 5(1) Large-Prime Transfer `(8.1)` -/

/-- **Sections 7–8 (`Theorem4_5LargePrime`, Thms 4(1)–(3) & 5(1) — Independent of `[OAI382]`):**
1. Theorem 4(1): genuine `Computable` extractor `extractRF : ℕ → ℕ × ℕ` outputting `(Ψ_k, pf)`
   with `isValidDeriv φ Ψ_k pf = true` (via `Computable.find`);
2. Theorem 4(2): genuine `ComputablePred (asym.laurentExpHolds k)` for every characteristic-`0`
   field `k` with `ComputablePred (asym.fieldRingHolds k)`;
3. Theorem 4(3): pseudofinite characterization and genuine `ComputablePred` decidability of `Th_asymp`;
4. Theorem 5(1): genuine `Computable` large-prime transfer functions `transferQp, transferZp : ℕ → ℕ × ℕ`
   outputting `(Ψ_k, P(φ))` with `2 ≤ P(φ)` and `(8.1)` for all primes `p > P(φ)` (independent of `[OAI382]`). -/
theorem target5_thm4_and_thm5_large_prime_transfer
    (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF) :
    (∃ extractRF : ℕ → ℕ × ℕ,
      Computable extractRF ∧
      ∀ φ : ℕ, asym.isValidDeriv φ (extractRF φ).1 (extractRF φ).2 = true) ∧
    (∀ k : asym.Char0Field,
      ComputablePred (asym.fieldRingHolds k) →
      ComputablePred (asym.laurentExpHolds k)) ∧
    ((∀ φ : ℕ,
        (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.qpExpHolds p φ) ↔
          asym.allPseudofiniteModelsHolds φ) ∧
      ComputablePred (fun φ : ℕ =>
        ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.qpExpHolds p φ)) ∧
    (∃ transferQp : ℕ → ℕ × ℕ,
      Computable transferQp ∧
      (∀ φ, 2 ≤ (transferQp φ).2) ∧
      (∀ φ p, p.Prime → (transferQp φ).2 < p →
        (asym.qpExpHolds p φ ↔ axFF.fpHolds p (transferQp φ).1))) ∧
    (∃ transferZp : ℕ → ℕ × ℕ,
      Computable transferZp ∧
      (∀ φ, 2 ≤ (transferZp φ).2) ∧
      (∀ φ p, p.Prime → (transferZp φ).2 < p →
        (asym.zpEpHolds p φ ↔ axFF.fpHolds p (transferZp φ).1))) := by
  sorry

/-! ### 6. Section 2 — Lemma 2.1(1)–(3) Torsion-Free Disks & Full-Disk Interdefinability -/

/-- **Section 2 (`DiskInterdefinability`, Lemma 2.1(1)–(3) — Unconditional scaling + model deductions):**
1. Unconditional numerical `c_p` scaling (`c_2 = 4` with `v_2(4) = 2 > 1/(2-1)`; `c_p = p` with
   `v_p(p) = 1 > 1/(p-1)` for `p ≥ 3`);
2. Lemma 2.1(1) over `ValuedExpDiskModel p` (given its root valuation bounds and exponential laws):
   torsion-freeness of `1 + 𝒟_K` for every positive integer `m_0 ≥ 1` (including `p ∣ m_0`);
3. Lemma 2.1(2) over `ValuedExpDiskModel p`: exact full-disk equivalence
   `(z ∈ 𝒟_K ∧ w = exp_p z) ↔ (z ∈ 𝒟_K ∧ w ∈ 1 + 𝒟_K ∧ w^{c_p} = E_p z)`, and for every
   admissible closed-subdisk radius `γ > 1/(p-1)` (`𝒟_{p,γ} ∩ K`, inclusive `≥`) there exists
   `N : ℕ` with `InClosedSubdisk γ ((expScaleVal p : ℝ) + N)` such that for every `x ∈ 𝒪_K`,
   the scaled argument `p^N · c_p · x` lies in `𝒟_{p,γ} ∩ K` (`= 0` or `val ≥ γ`) and
   `w = E_p x ↔ (w ∈ 1 + 𝒟_K ∧ w^{p^N} = exp_p (p^N · c_p · x))`;
4. Lemma 2.1(3) over `FiniteExtExpLogModel p e` (given its `p`-th power valuation recurrence step
   and logarithm laws): `m_K`-step binomial power-boosting `(1 + y)^{p^{m_K}} ∈ 1 + 𝒟_K` and exact
   `log_p|_{1 + 𝔪_K}` equivalence;
5. Unique `m_0`-th root elimination (`m_0 ≥ 1`, including `p ∣ m_0`) in `1 + 𝒟_K`. -/
theorem target6_lem21_torsion_free_disk_interdefinability :
    (∀ p : ℕ, p.Prime →
      (p = 2 → expScale p = 4 ∧ expScaleVal p = 2) ∧
      (3 ≤ p → expScale p = p ∧ expScaleVal p = 1) ∧
      InOpenConvDisk p (expScaleVal p : ℝ)) ∧
    (∀ {p : ℕ} (M : ValuedExpDiskModel p),
      letI := M.ringK
      ∀ (ζ : M.K) (m0 : ℕ), 1 ≤ m0 → M.inOnePlusDisk ζ → ζ ^ m0 = 1 → ζ = 1) ∧
    (∀ {p : ℕ} (M : ValuedExpDiskModel p),
      letI := M.ringK
      (∀ z w : M.K,
        (M.inDisk z ∧ w = M.expP z) ↔
          (M.inDisk z ∧ M.inOnePlusDisk w ∧ w ^ (expScale p) = M.Ep z)) ∧
      (∀ (γ : ℚ), ValidSubdiskRadius p γ →
        ∃ N : ℕ, InClosedSubdisk γ ((expScaleVal p : ℝ) + (N : ℝ)) ∧
          ∀ x w : M.K, M.inRing x →
            ((((p ^ N * expScale p : ℕ) : M.K) * x) = 0 ∨
              InClosedSubdisk γ (M.val (((p ^ N * expScale p : ℕ) : M.K) * x))) ∧
            (w = M.Ep x ↔
              (M.inOnePlusDisk w ∧ w ^ (p ^ N) = M.expP (((p ^ N * expScale p : ℕ) : M.K) * x))))) ∧
    (∀ {p e : ℕ} (M : FiniteExtExpLogModel p e),
      letI := M.ringK
      (∀ u : M.K, M.inOnePlusMax u → M.inOnePlusDisk (u ^ (p ^ logBoostSteps p e))) ∧
      (∀ u v : M.K,
        (M.inOnePlusMax u ∧ v = M.logP u) ↔
          (M.inOnePlusMax u ∧ M.inDisk (((p ^ logBoostSteps p e : ℕ) : M.K) * v) ∧
            M.expP (((p ^ logBoostSteps p e : ℕ) : M.K) * v) = u ^ (p ^ logBoostSteps p e)))) ∧
    (∀ {p : ℕ} (M : ValuedExpDiskModel p),
      letI := M.ringK
      ∀ (w1 w2 : M.K) (m0 : ℕ), 1 ≤ m0 →
        M.inOnePlusDisk w1 → M.inOnePlusDisk w2 → w1 ^ m0 = w2 ^ m0 → w1 = w2) := by
  sorry

/-! ### 7. Section 2 — Lemma 2.2 Tower Spec & Lemma 2.4(1)–(2) Adjugate & Nakayama -/

/-- **Section 2 (`LocalAlgebraAdjugate`, Lemmas 2.2 & 2.4(1)–(2) — Independent of `[OAI382]`):**
1. Lemma 2.2: Two-polynomial tower computability (`Q_n, H_n`), `1 ≤ d_n ≤ D_n`, and `GL_{D_n}(ℤ)`
   action matrices on a `ℤ`-basis of the `G_n`-stable lattice `𝒪_{F_n}`;
2. Lemma 2.4(1): Unconditional Cramer/adjugate annihilation identity for the tangential operator
   `D_t`, plus full `N × N` nonsingular Jacobian tuple at an isolated zero over `IsolatedZeroAnalyticData`;
3. Lemma 2.4(2): Unconditional localized Nakayama prime-ideal certificate in any Noetherian
   commutative ring `A` with prime ideal `I`: starting from `I_I ≤ (Q_1, ..., Q_N)_I ⊔ I_I^2`,
   produces a single common `R ∉ I` and `B_{ℓ,j} ∈ A` with `R * P_ℓ = ∑_j B_{ℓ,j} * Q_j`. -/
theorem target7_lem22_and_lem24_tower_adjugate_nakayama
    (tower : KrasnerTowerData) :
    (Computable₂ tower.polyQCode ∧ Computable₂ tower.polyHCode ∧
      Computable₂ tower.localDeg ∧ Computable₂ tower.globalDeg ∧
      ∀ p n, p.Prime → 1 ≤ n →
        1 ≤ tower.localDeg p n ∧ tower.localDeg p n ≤ tower.globalDeg p n ∧
        ∀ σ : Fin (tower.galoisOrder p n), IsUnit (tower.actionMat p n σ).det) ∧
    (∀ {A : Type} [CommRing A] {r : ℕ} (J : Matrix (Fin r) (Fin r) A) (v : Fin r → A) (k : Fin r),
      J.det * v k - ∑ i : Fin r, ∑ s : Fin r, (J.adjugate i s * v s) * J k i = 0) ∧
    (∀ {R : Type} [CommRing R] {N : ℕ} (D : IsolatedZeroAnalyticData R N),
      letI := D.ringA
      ∃ (qs : Fin N → D.A),
        (∀ i, D.evalAt (qs i) = 0) ∧
        IsUnit (D.evalAt (Matrix.det (fun i j : Fin N => D.deriv j (qs i))))) ∧
    (∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [I.IsPrime]
      {N q : ℕ} (Q : Fin N → A) (P : Fin q → A),
      (∀ j, Q j ∈ I) → (∀ ℓ, P ℓ ∈ I) →
      (Ideal.map (algebraMap A (Localization.AtPrime I)) I ≤
        Ideal.span (Set.range (fun j => algebraMap A (Localization.AtPrime I) (Q j))) ⊔
        (Ideal.map (algebraMap A (Localization.AtPrime I)) I) ^ 2) →
      ∃ (R : A) (B : Fin q → Fin N → A),
        R ∉ I ∧ ∀ ℓ : Fin q, R * P ℓ = ∑ j : Fin N, B ℓ j * Q j) := by
  sorry

/-! ### 8. Section 3 — Theorem 1 Local `p`-Adic Decidability (Uses `[OAI382]`) -/

/-- **Section 3 (`Theorem1_LocalPadic`, Theorem 1 — Uses `[OAI382]`):**
1. Genuine joint `ComputablePred` in `(p, φ)` for `ℤ_{p,EC}` (derived via existential `REPred`
   from `schanuel.padic_schanuel` and `tower`, plus Post's theorem);
2. Genuine joint `ComputablePred` in `(p, φ)` for `(ℚ_p, +, -, ·, 0, 1, exp_p|_{𝒟_{ℚ_p}}, log_p|_{1+𝔪_{ℚ_p}})`,
   `(ℚ_p, +, -, ·, 0, 1, exp_p|_{𝒟_{ℚ_p}})`, and `(ℤ_p, +, -, ·, 0, 1, E_p)` (`c_2 = 4`);
3. Genuine `ComputablePred` for every prime `p` and every finite extension `K / ℚ_p` on
   `(K, +, -, ·, 0, 1, exp_p|_{𝒟_K}, log_p|_{1 + 𝔪_K})`. -/
theorem target8_thm1_local_padic_decidability
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel) :
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.zpecHolds s.1 s.2) ∧
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.qpExpLogHolds s.1 s.2) ∧
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.qpExpHolds s.1 s.2) ∧
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.zpEpHolds s.1 s.2) ∧
    (∀ (p : ℕ), p.Prime → ∀ (K : loc.FinExt p),
      ComputablePred (fun φ : ℕ => loc.finExtExpLogHolds K φ)) := by
  sorry

/-! ### 9. Section 4 — Theorem 2 `ℂ_p` Full-Disk & Closed-Subdisk Decidability (Uses `[OAI382]`) -/

/-- **Section 4 (`Theorem2_CpFullDisk`, Theorem 2 — Uses `[OAI382]` via Theorem 1):**
For every prime `p`:
1. Genuine `ComputablePred` decidability of `𝒪_{p,exp}` (routed through Theorem 1 on positive
   levels `𝒪_{K_n, exp}`, `1 ≤ n`, via `[Mar13, Prop. 6.4.1 & Thm 6.3.6]` + Post's theorem);
2. Theorem 2(1): Genuine `ComputablePred` decidability AND formula-level (free-variable) computable
   effective model-completeness of `(ℂ_p, +, -, ·, 0, 1, 𝒪_{ℂ_p}, exp_p|_{𝒟_p})` on strict `𝒟_p`
   (full `log_p|_{1 + 𝔪_{ℂ_p}}` decidability excluded);
3. Theorem 2(2): For every rational `γ > 1 / (p - 1)` (`ValidSubdiskRadius p γ`), genuine
   `ComputablePred` decidability AND formula-level computable effective model-completeness on
   the inclusive closed subdisk `𝒟_{p,γ}`. -/
theorem target9_thm2_cp_full_disk_decidability
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel)
    {p : ℕ} (cp : CpFullDiskSystem tower schanuel loc p) :
    ComputablePred cp.ocpExpHolds ∧
    (ComputablePred cp.cpOpenDiskHolds ∧
      ∃ toEx : ℕ → ℕ, Computable toEx ∧
        ∀ φ env, cp.isCpOpenExFormula (toEx φ) ∧
          (cp.cpOpenFormulaHolds φ env ↔ cp.cpOpenFormulaHolds (toEx φ) env)) ∧
    (∀ (γ : ℚ) (hγ : ValidSubdiskRadius p γ),
      ComputablePred (cp.cpClosedSubdiskHolds γ hγ) ∧
      ∃ toEx : ℕ → ℕ, Computable toEx ∧
        ∀ φ env, cp.isCpClosedExFormula γ hγ (toEx φ) ∧
          (cp.cpClosedFormulaHolds γ hγ φ env ↔ cp.cpClosedFormulaHolds γ hγ (toEx φ) env)) := by
  sorry

/-! ### 10. Section 8 — Theorem 5(2) Full Uniform Decidability Across All Primes (Uses `[OAI382]`) -/

/-- **Section 8 (`Theorem5_UniformAllPrimes`, Theorem 5(2) — Wiring Thm 5(1) + `[Ax68]` + Thm 1):**
Combines Theorem 5(1) (from `AsymptoticExpAKESystem`, independent of `[OAI382]`), `[Ax68, Thm 13'']`,
and Theorem 1 (`p ≤ P(φ)`) to establish all four genuine `ComputablePred` / `Computable` decision
results for BOTH `(ℚ_p, +, ·, exp_p|_{𝒟_{ℚ_p}})` and `(ℤ_p, +, ·, E_p)` (`c_2 = 4`):
1. Single joint `(p, φ)` algorithm;
2. Single all-primes algorithm;
3. Single cofinitely-many-primes algorithm PLUS a genuine `Computable` threshold `P_0(φ)`
   (constructed via `Computable.find`, with no pre-assumed cutoff);
4. Single infinitely-many-primes algorithm. -/
theorem target10_thm5_uniform_all_primes_decidability
    (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF)
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel)
    (hQpAgree : ∀ p φ, p.Prime → (asym.qpExpHolds p φ ↔ loc.qpExpHolds p φ))
    (hZpAgree : ∀ p φ, p.Prime → (asym.zpEpHolds p φ ↔ loc.zpEpHolds p φ)) :
    (ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ asym.qpExpHolds s.1 s.2) ∧
      ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ asym.zpEpHolds s.1 s.2)) ∧
    (ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → asym.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → asym.zpEpHolds p φ)) ∧
    (ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.qpExpHolds p φ) ∧
      (∃ P0 : ℕ → ℕ, Computable P0 ∧
        ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → asym.qpExpHolds p φ) →
          ∀ p : ℕ, p.Prime → P0 φ < p → asym.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.zpEpHolds p φ) ∧
      (∃ P0 : ℕ → ℕ, Computable P0 ∧
        ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → asym.zpEpHolds p φ) →
          ∀ p : ℕ, p.Prime → P0 φ < p → asym.zpEpHolds p φ)) ∧
    (ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ asym.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ asym.zpEpHolds p φ)) := by
  sorry

end ExponentialAKE
