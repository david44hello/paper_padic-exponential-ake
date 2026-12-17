/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Definitions and Typed Interfaces for `ExponentialAKE`

This module defines the shared concrete mathematical objects and non-circular typed interfaces
for the paper *One Algorithm Decides p-Adic Exponential Fields Across All Primes*:

1. **Torsion-free disks & scaling (Section 2, Lemma 2.1):**
   Exact scaling factor `expScale p` (`4` at `p = 2`, `p` at `p ≥ 3`), strict open convergence disk
   `InOpenConvDisk p v` (`v > 1/(p-1)`), inclusive closed subdisk `InClosedSubdisk γ v` (`v ≥ γ`),
   finite-extension boosting parameters `ramifiedDiskThreshold` (`r_K`) and `logBoostSteps` (`m_K`),
   and algebraic disk/exponential structures (noting that the unrestricted `p`-adic logarithm exists
   on `1 + 𝔪_{ℂ_p}` with infinite torsion kernel `μ_{p^∞}`, while uniform finite power-boosting and
   full-log decidability are treated only on finite extensions `K/ℚ_p`).
2. **Uniform Gevrey separated power series `𝒢` (Section 5, Def. 5.1, Lemmas 5.2–5.3, Thms 5.4–5.5):**
   Concrete `FormalMixedSeries m n`, `IsUniformGevrey` using Mathlib `padicValRat`, the concrete
   exponential series `expSeries ∈ 𝒢_{0,1}`, weighted ultrametric valuation functionals, explicit
   prime convergence threshold `gevreyPrimeThreshold`, exact Hironaka–Grauert mixed monomial order
   `mixedOrderLt`, Hironaka partition, and formal Neumann division interface.
3. **Effective strictly convergent Gevrey system `𝒲_exp` (Section 7, Def. 7.1, Prop. 7.2, Thm 7.3):**
   Annotated construction-tree AST `SynTree`, explicit recursive Gevrey bound extractor
   `synTreeBounds` and threshold `synTreeThreshold`, non-circular differential Ax–Schanuel interface
   (`DiffAxSchanuelInterface`, explicitly requiring nonzero `y_i`, `0 < k`, and independence modulo
   constants), and `[CL17, Prop. 3.3.7]` faithful-flat separated extension interface — all
   independent of `[OAI382]`.
4. **Separated analytic structures, Denef–Pas sentence-level QE consequence (Section 6, Thm 6.1),
   Exponential AKE (Thm 3), Laurent / asymptotic decidability (Thm 4), and explicit large-prime
   transfer (Thm 5(1)):**
   Shared language coding `ExpLanguageCoding`, separate closed-block (`π : Equiv.Perm (Fin m)`)
   and open-block (`τ : Equiv.Perm (Fin n)`) permutation covariance, arbitrary value groups
   `Γ_K, Γ_L`, indexed admissible model family `ake.Model` with pure RF/VG Boolean-combination QE
   (never assuming AKE), uniformizer-automorphism transfer for `ℒ_E`, genuine Mathlib `Computable` /
   `ComputablePred` / `REPred` on `ℕ` and `ℕ × ℕ`, and `[Ax68]` prime-field decision interface — all
   independent of `[OAI382]`.
5. **Local algebra (Lemmas 2.2 & 2.4), Theorem 1, Theorem 2, and Theorem 5(2):**
   Two-polynomial Krasner tower (`Q_n`, `H_n`) distinguishing global `D_N = [F_N : ℚ]` vs. local
   `d_N = [K_N : ℚ_p]` with `GL_{D_N}(ℤ)` action matrices, `PadicSchanuelInterface` (`[OAI382, Thm A]`
   on `𝒟_p`), Section 3 uniform-in-`p` upgrade of `[Mar17, Thm 9.5]`, Section 4 `[Mar13]`
   bi-interpretation with formula-level (free-variable) effective model-completeness, and Section 8
   uniform all-primes decision procedures in Theorem 5(2).
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators Matrix Polynomial

/-! ## Section 1: Scaling Factor `c_p`, Strict Open Disk vs. Inclusive Closed Subdisk, & Lemma 2.1 -/

/-- Exact scaling integer `c_p`: `4` when `p = 2` and `p` when `p ≥ 3`. -/
def expScale (p : ℕ) : ℕ := if p = 2 then 4 else p

/-- `p`-adic valuation `v_p(c_p)`: `2` when `p = 2` and `1` when `p ≥ 3`. -/
def expScaleVal (p : ℕ) : ℕ := if p = 2 then 2 else 1

/-- Strict membership in the maximal open convergence disk `𝒟_p = {x : v_p(x) > 1/(p-1)}`. -/
def InOpenConvDisk (p : ℕ) (v : ℝ) : Prop :=
  (1 : ℝ) / ((p : ℝ) - 1) < v

/-- Inclusive membership in the closed subdisk `𝒟_{p,γ} = {z : v_p(z) ≥ γ}`. -/
def InClosedSubdisk (γ : ℚ) (v : ℝ) : Prop :=
  (γ : ℝ) ≤ v

/-- Admissible rational closed-subdisk radius `γ > 1/(p-1)`. -/
def ValidSubdiskRadius (p : ℕ) (γ : ℚ) : Prop :=
  (1 : ℝ) / ((p : ℝ) - 1) < (γ : ℝ)

/-- Finite-extension disk threshold `r_K = ⌊e / (p - 1)⌋ + 1` (Lemma 2.1(3)). -/
def ramifiedDiskThreshold (p e : ℕ) : ℕ :=
  e / (p - 1) + 1

/-- Finite-extension power-boosting step count `m_K` (Lemma 2.1(3)):
`⌈log_p(r_K)⌉ + 1` for `p ≥ 3`, and `⌈log_2(r_K)⌉ + 2` for `p = 2`. -/
def logBoostSteps (p e : ℕ) : ℕ :=
  Nat.clog p (ramifiedDiskThreshold p e) + (if p = 2 then 2 else 1)

/-- Binomial `p`-th power valuation recurrence step `α ↦ min (1 + α) (p * α)` from Lemma 2.1(3). -/
def binomValStep (p : ℕ) (α : ℝ) : ℝ :=
  min (1 + α) ((p : ℝ) * α)

/-- Iterated binomial `p`-th power valuation lower bound after `k` `p`-powering steps. -/
def binomValIter (p : ℕ) : ℕ → ℝ → ℝ
  | 0, α => α
  | k + 1, α => binomValIter p k (binomValStep p α)

/-- Algebraic model of a complete or `exp_p`-closed subfield `K ⊆ ℂ_p` equipped with its valuation
`v`, strict open convergence disk `𝒟_K`, multiplicative unit group `1 + 𝒟_K` (derived torsion-free
from the cyclotomic valuation bound, never assumed torsion-free), and isometric exponential
isomorphism `exp_p : (𝒟_K, +) ≃* (1 + 𝒟_K, ·)` with `E_p(z) = exp_p(c_p · z)`. -/
structure ValuedExpDiskModel (p : ℕ) where
  hp : Nat.Prime p
  K : Type
  ringK : CommRing K
  val : K → ℝ
  /-- Disk carrier `𝒟_K` as `z = 0 ∨ InOpenConvDisk p (val z)`. -/
  inDisk : K → Prop
  inDisk_spec : ∀ z, inDisk z ↔ z = 0 ∨ InOpenConvDisk p (val z)
  /-- Additive closure and `ℕ`-scaling of `𝒟_K`. -/
  inDisk_zero : inDisk 0
  inDisk_add : ∀ x y, inDisk x → inDisk y → inDisk (x + y)
  inDisk_nsmul : ∀ (n : ℕ) (x : K), inDisk x → inDisk ((n : K) * x)
  /-- Valuation ring `𝒪_K` and maximal ideal `𝔪_K`. -/
  inRing : K → Prop
  inMaxIdeal : K → Prop
  disk_subset_maxIdeal : ∀ z, inDisk z → inMaxIdeal z
  maxIdeal_subset_ring : ∀ z, inMaxIdeal z → inRing z
  scale_maps_ring_to_disk : ∀ z, inRing z → inDisk ((expScale p : K) * z)
  pow_scale_maps_ring_to_disk : ∀ (N : ℕ) (z : K), inRing z →
    inDisk (((p ^ N * expScale p : ℕ) : K) * z)
  /-- Valuation law for scaled integral arguments `p^N · c_p · x` (`x ∈ 𝒪_K`):
  either the scaled argument is `0` or its valuation is at least `v_p(c_p) + N`. -/
  val_pow_scale_ge : ∀ (N : ℕ) (x : K), inRing x →
    (((p ^ N * expScale p : ℕ) : K) * x) = 0 ∨
      (expScaleVal p : ℝ) + (N : ℝ) ≤ val (((p ^ N * expScale p : ℕ) : K) * x)
  /-- `1 + 𝒟_K` is a multiplicative subgroup of `K` with inverses in `1 + 𝒟_K`. -/
  inOnePlusDisk : K → Prop
  inOnePlusDisk_iff : ∀ w, inOnePlusDisk w ↔ inDisk (w - 1)
  onePlusDisk_mul : ∀ u v, inOnePlusDisk u → inOnePlusDisk v → inOnePlusDisk (u * v)
  onePlusDisk_inv : ∀ u, inOnePlusDisk u → ∃ u', inOnePlusDisk u' ∧ u * u' = 1
  /-- Valuation bound on `p`-power roots of unity: any primitive `p^j`-th root of unity (`j ≥ 1`)
  satisfies `v_p(ζ - 1) ≤ 1 / (p - 1)` (from `Φ_{p^j}`). -/
  p_power_root_val_le : ∀ (ζ : K) (j : ℕ), 1 ≤ j → ζ ≠ 1 → ζ ^ (p ^ j) = 1 →
    ¬ InOpenConvDisk p (val (ζ - 1))
  /-- Prime-to-`p` roots of unity in `1 + 𝔪_K` are trivial (`X^ℓ - 1` separable over `𝔽̄_p`). -/
  coprime_root_trivial : ∀ (ζ : K) (ℓ : ℕ), 1 ≤ ℓ → Nat.Coprime p ℓ →
    inMaxIdeal (ζ - 1) → ζ ^ ℓ = 1 → ζ = 1
  /-- Totalized exponential `exp_p` (zero outside `𝒟_K`) and scaled exponential `E_p` on `𝒪_K`. -/
  expP : K → K
  Ep : K → K
  expP_maps_disk : ∀ z, inDisk z → inOnePlusDisk (expP z)
  expP_add : ∀ x y, inDisk x → inDisk y → expP (x + y) = expP x * expP y
  expP_zero : expP 0 = 1
  expP_outside : ∀ z, ¬ inDisk z → expP z = 0
  Ep_def : ∀ z, inRing z → Ep z = expP ((expScale p : K) * z)
  /-- `exp_p` is injective on `𝒟_K`. -/
  expP_inj : ∀ x y, inDisk x → inDisk y → expP x = expP y → x = y

/-- Extension of `ValuedExpDiskModel` to a finite extension `K/ℚ_p` of ramification index `e ≥ 1`,
carrying the homomorphism `log_p : (1 + 𝔪_K, ·) → (K, +)` together with the discrete lower bound
`1/e` on `𝔪_K \ {0}` enabling uniform finite `m_K`-step power-boosting into `1 + 𝒟_K`
(whereas on `ℂ_p`, `log_p` exists on `1 + 𝔪_{ℂ_p}` with infinite torsion kernel `μ_{p^∞}`, so
uniform finite boosting and full-log decidability are excluded from Theorem 2). -/
structure FiniteExtExpLogModel (p e : ℕ) extends ValuedExpDiskModel p where
  he : 1 ≤ e
  inOnePlusMax : K → Prop
  inOnePlusMax_iff : ∀ u, inOnePlusMax u ↔ inMaxIdeal (u - 1)
  onePlusMax_mul : ∀ u v, inOnePlusMax u → inOnePlusMax v → inOnePlusMax (u * v)
  /-- Discrete valuation of `K`: `val y ≥ 1 / e` for every nonzero `y ∈ 𝔪_K`. -/
  maxIdeal_val_ge : ∀ y, inMaxIdeal y → y ≠ 0 → (1 : ℝ) / (e : ℝ) ≤ val y
  /-- Binomial `p`-th power valuation bound on `1 + 𝔪_K`:
  `val ((1 + y)^p - 1) ≥ min (1 + val y) (p * val y)`. -/
  pow_p_val_step : ∀ y, inMaxIdeal y →
    (1 + y) ^ p - 1 = 0 ∨ binomValStep p (val y) ≤ val ((1 + y) ^ p - 1)
  pow_p_preserves_max : ∀ y, inMaxIdeal y → inMaxIdeal ((1 + y) ^ p - 1)
  /-- `log_p : (1 + 𝔪_K, ·) → (K, +)` is a homomorphism agreeing with `exp_p⁻¹` on `1 + 𝒟_K`,
  and multiplication by `p` is injective on `K` (characteristic `0`). -/
  logP : K → K
  logP_mul : ∀ u v, inOnePlusMax u → inOnePlusMax v → logP (u * v) = logP u + logP v
  logP_one : logP 1 = 0
  logP_expP : ∀ z, inDisk z → logP (expP z) = z
  expP_logP : ∀ u, inOnePlusDisk u → expP (logP u) = u
  p_mul_inj : ∀ x y : K, (p : K) * x = (p : K) * y → x = y

/-! ## Section 2: Uniform Gevrey Separated Power Series `𝒢_{m,n}` (Section 5) -/

/-- Total degree `|α| = ∑_i α_i` of a multi-index `α : Fin k → ℕ`. -/
def multiDeg {k : ℕ} (α : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, α i

/-- A formal power series `f(ξ, ρ) = ∑_{μ,ν} c_{μ,ν} ξ^μ ρ^ν ∈ ℚ[ξ][[ρ]]`
(for each fixed `ν ∈ ℕ^n`, only finitely many `μ ∈ ℕ^m` have nonzero coefficient). -/
structure FormalMixedSeries (m n : ℕ) where
  coeff : (Fin m → ℕ) → (Fin n → ℕ) → ℚ
  finite_xi : ∀ ν : Fin n → ℕ, {μ : Fin m → ℕ | coeff μ ν ≠ 0}.Finite

/-- **Definition 5.1 (Uniform Gevrey separated power series):**
`f ∈ 𝒢_{m,n}` with parameters `(B, C, S)` iff `B, C ≥ 0`, every nonzero term satisfies
`|μ| ≤ B(1 + |ν|)`, and for every prime `p ∉ S` every nonzero term satisfies
`v_p(c_{μ,ν}) ≥ -C |ν| / (p - 1)`. -/
def IsUniformGevrey {m n : ℕ} (f : FormalMixedSeries m n)
    (B C : ℝ) (S : Finset ℕ) : Prop :=
  0 ≤ B ∧ 0 ≤ C ∧
  (∀ μ ν, f.coeff μ ν ≠ 0 → (multiDeg μ : ℝ) ≤ B * (1 + (multiDeg ν : ℝ))) ∧
  (∀ p, Nat.Prime p → p ∉ S → ∀ μ ν, f.coeff μ ν ≠ 0 →
    -(C * (multiDeg ν : ℝ)) / ((p : ℝ) - 1) ≤ (padicValRat p (f.coeff μ ν) : ℝ))

/-- Membership in the uniform Gevrey ring `𝒢_{m,n}`. -/
def InGevreyRing {m n : ℕ} (f : FormalMixedSeries m n) : Prop :=
  ∃ (B C : ℝ) (S : Finset ℕ), IsUniformGevrey f B C S

/-- The concrete exponential series `exp(ρ_1) = ∑_{k=0}^∞ ρ_1^k / k! ∈ ℚ[[ρ_1]]`. -/
def expSeries : FormalMixedSeries 0 1 where
  coeff := fun _ ν => (1 : ℚ) / ((ν 0).factorial : ℚ)
  finite_xi := fun _ => Set.toFinite _

/-- Log-base-`p` weighted ultrametric valuation of a nonzero term `c_{μ,ν} ξ^μ ρ^ν`:
`((p - 1) * v_p(c) - η·μ + K·ν)`. The norm inequality
`|c|_p · p^{(η·μ - K·ν)/(p-1)} ≤ p^{M/(p-1)}` is equivalent to `-M ≤ weightedTermVal`. -/
def weightedTermVal {m n : ℕ} (p : ℕ) (η : Fin m → ℝ) (K : Fin n → ℝ)
    (μ : Fin m → ℕ) (ν : Fin n → ℕ) (c : ℚ) : ℝ :=
  ((p : ℝ) - 1) * (padicValRat p c : ℝ) -
    (∑ i : Fin m, η i * (μ i : ℝ)) + (∑ j : Fin n, K j * (ν j : ℝ))

/-- Real weighted ultrametric term norm `|c|_p · p^{(η·μ - K·ν)/(p-1)}` (`0` when `c = 0`). -/
noncomputable def weightedTermNorm {m n : ℕ} (p : ℕ) (η : Fin m → ℝ) (K : Fin n → ℝ)
    (μ : Fin m → ℕ) (ν : Fin n → ℕ) (c : ℚ) : ℝ :=
  if c = 0 then 0 else (p : ℝ) ^ (-(weightedTermVal p η K μ ν c) / ((p : ℝ) - 1))

/-- Boundedness of the weighted ultrametric norm `‖f‖_{p,η,K} ≤ p^{M/(p-1)}` (Lemma 5.2). -/
def WeightedNormLe {m n : ℕ} (f : FormalMixedSeries m n) (p : ℕ)
    (η : Fin m → ℝ) (K : Fin n → ℝ) (M : ℝ) : Prop :=
  ∀ μ ν, f.coeff μ ν ≠ 0 → weightedTermNorm p η K μ ν (f.coeff μ ν) ≤ (p : ℝ) ^ (M / ((p : ℝ) - 1))

/-- Explicit prime threshold `P(f) = max({2} ∪ S ∪ {⌊C⌋_+ + 1})` from Lemma 5.3. -/
noncomputable def gevreyPrimeThreshold (C : ℝ) (S : Finset ℕ) : ℕ :=
  max 2 (max (S.sup id) (Nat.floor C + 1))

/-! ## Section 3: Hironaka–Grauert Mixed Monomial Order & Division (Theorems 5.4 & 5.5) -/

/-- Standard strict lexicographic order on `Fin k → ℕ`: first differing index satisfies `a j < b j`. -/
def lexLt {k : ℕ} (a b : Fin k → ℕ) : Prop :=
  ∃ j : Fin k, (∀ i : Fin k, i < j → a i = b i) ∧ a j < b j

/-- Exact mixed monomial order `≺` on `ℕ^m × ℕ^n` from Theorem 5.4(1)–(4):
1. `|ν| < |ν'|`, or
2. `|ν| = |ν'|` and `ν <_{lex} ν'`, or
3. `ν = ν'` and `|μ| > |μ'|`, or
4. `ν = ν'`, `|μ| = |μ'|`, and `μ >_{lex} μ'`. -/
def mixedOrderLt {m n : ℕ} (x y : (Fin m → ℕ) × (Fin n → ℕ)) : Prop :=
  multiDeg x.2 < multiDeg y.2 ∨
  (multiDeg x.2 = multiDeg y.2 ∧ lexLt x.2 y.2) ∨
  (x.2 = y.2 ∧ multiDeg y.1 < multiDeg x.1) ∨
  (x.2 = y.2 ∧ multiDeg x.1 = multiDeg y.1 ∧ lexLt y.1 x.1)

/-- Linear weight functional `L(μ, ν) = K·ν - η·μ` from Theorem 5.4. -/
def weightFunctional {m n : ℕ} (η : Fin m → ℝ) (K : Fin n → ℝ)
    (μ : Fin m → ℕ) (ν : Fin n → ℕ) : ℝ :=
  (∑ j : Fin n, K j * (ν j : ℝ)) - (∑ i : Fin m, η i * (μ i : ℝ))

/-- Componentwise order `(μ_1, ν_1) ≤ (μ_2, ν_2)` in `ℕ^m × ℕ^n` (monomial divisibility). -/
def monoDivides {m n : ℕ} (a b : (Fin m → ℕ) × (Fin n → ℕ)) : Prop :=
  (∀ i : Fin m, a.1 i ≤ b.1 i) ∧ (∀ j : Fin n, a.2 j ≤ b.2 j)

/-- Disjoint Hironaka cone `Δ_i` for divisor `i : Fin r` given initial monomials `inits`. -/
def inHironakaCone {m n r : ℕ} (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ))
    (i : Fin r) (x : (Fin m → ℕ) × (Fin n → ℕ)) : Prop :=
  monoDivides (inits i) x ∧ ∀ j : Fin r, j < i → ¬ monoDivides (inits j) x

/-- Hironaka remainder cone `Δ_0 = ℕ^{m+n} \ ⋃_i Δ_i`. -/
def inRemainderCone {m n r : ℕ} (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ))
    (x : (Fin m → ℕ) × (Fin n → ℕ)) : Prop :=
  ∀ i : Fin r, ¬ monoDivides (inits i) x

/-- Initial monomial specification `in(f) = init` under `mixedOrderLt`. -/
def IsInitialMono {m n : ℕ} (f : FormalMixedSeries m n)
    (init : (Fin m → ℕ) × (Fin n → ℕ)) : Prop :=
  f.coeff init.1 init.2 ≠ 0 ∧
  ∀ μ ν, f.coeff μ ν ≠ 0 → (μ, ν) ≠ init → mixedOrderLt init (μ, ν)

/-- Formal series addition on `FormalMixedSeries m n`. -/
def seriesAdd {m n : ℕ} (f g : FormalMixedSeries m n) : FormalMixedSeries m n where
  coeff := fun μ ν => f.coeff μ ν + g.coeff μ ν
  finite_xi := fun ν => by
    refine ((f.finite_xi ν).union (g.finite_xi ν)).subset ?_
    intro μ hμ
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hμ ⊢
    by_contra h
    push Not at h
    exact hμ (by simp [h.1, h.2])

/-- Formal zero series in `FormalMixedSeries m n`. -/
def seriesZero (m n : ℕ) : FormalMixedSeries m n where
  coeff := fun _ _ => 0
  finite_xi := fun _ => by simp

/-- Formal scalar multiplication by `q : ℚ`. -/
def seriesSmul {m n : ℕ} (q : ℚ) (f : FormalMixedSeries m n) : FormalMixedSeries m n where
  coeff := fun μ ν => q * f.coeff μ ν
  finite_xi := fun ν => (f.finite_xi ν).subset (fun μ hμ => by
    simp only [Set.mem_ofPred_eq, mul_ne_zero_iff] at hμ ⊢
    exact hμ.2)

/-- Interface packaging a formal multiplication and norm-controlled Neumann division on
`FormalMixedSeries m n`: given divisors `f_i` with unit leading coefficients outside `S` and
strict uniform contraction factor `p^{-δ/(p-1)} < 1` (both constructed unconditionally in
`HironakaGevrey.lean`), formal Neumann iteration outputs quotients `h_i`, remainder `R`, and
an existential nonnegative norm bound `M1 ≥ 0` bounding all `‖h_i‖_{p,η',K'}` for all `p ∉ S`. -/
structure FormalSeriesAlgebraInterface (m n : ℕ) where
  mul : FormalMixedSeries m n → FormalMixedSeries m n → FormalMixedSeries m n
  mul_gevrey : ∀ {f g B1 C1 B2 C2 S1 S2},
    IsUniformGevrey f B1 C1 S1 → IsUniformGevrey g B2 C2 S2 →
    IsUniformGevrey (mul f g) (B1 + B2) (max C1 C2) (S1 ∪ S2)
  /-- Norm-controlled formal Neumann division outputting an existential `M1 ≥ 0` for the quotients
  (matching the paper's `M = max(0, Λ(B max η + max_i L(μ_i, ν_i)))`). -/
  neumann_division :
    ∀ {r : ℕ} (g : FormalMixedSeries m n) (fs : Fin r → FormalMixedSeries m n)
      (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ))
      (η' : Fin m → ℝ) (K' : Fin n → ℝ) (S : Finset ℕ) (M0 δ : ℝ),
      (∀ i, 0 < η' i) → (∀ j, 0 < K' j) → 0 ≤ M0 → 0 < δ →
      (∀ i, IsInitialMono (fs i) (inits i)) →
      (∀ p, Nat.Prime p → p ∉ S → ∀ i,
        padicValRat p ((fs i).coeff (inits i).1 (inits i).2) = 0) →
      (∀ p, Nat.Prime p → p ∉ S → WeightedNormLe g p η' K' M0) →
      (∀ p, Nat.Prime p → p ∉ S → ∀ i μ ν,
        (fs i).coeff μ ν ≠ 0 → (μ, ν) ≠ inits i →
          weightedTermNorm p η' K' μ ν ((fs i).coeff μ ν) ≤
            (p : ℝ) ^ (-δ / ((p : ℝ) - 1)) *
              weightedTermNorm p η' K' (inits i).1 (inits i).2
                ((fs i).coeff (inits i).1 (inits i).2)) →
      ∃ (hs : Fin r → FormalMixedSeries m n) (R : FormalMixedSeries m n) (M1 : ℝ),
        0 ≤ M1 ∧
        (∀ μ ν, g.coeff μ ν =
          (∑ i : Fin r, (mul (hs i) (fs i)).coeff μ ν) + R.coeff μ ν) ∧
        (∀ i μ ν, (hs i).coeff μ ν ≠ 0 →
          inHironakaCone inits i (fun a => μ a + (inits i).1 a, fun b => ν b + (inits i).2 b)) ∧
        (∀ μ ν, R.coeff μ ν ≠ 0 → inRemainderCone inits (μ, ν)) ∧
        (∀ p, Nat.Prime p → p ∉ S → WeightedNormLe R p η' K' M0) ∧
        (∀ p, Nat.Prime p → p ∉ S → ∀ i, WeightedNormLe (hs i) p η' K' M1)

/-! ## Section 4: Strictly Convergent Gevrey System `𝒲_exp` & Theorem 7.3 (Independent of `[OAI382]`) -/

/-- Annotated construction-tree AST for formal expressions `τ ∈ Syn_m` of Definition 7.1, carrying
explicit prime-denominator and Weierstrass-division bound annotations for Proposition 7.2(1). -/
inductive SynTree : Type
  | constRat (q : ℚ)
  | varT
  | varXi (i : ℕ)
  | expXi (i : ℕ)
  | add (a b : SynTree)
  | mul (a b : SynTree)
  | perm (πCode : ℕ) (a : SynTree)
  | subst (f : SynTree) (hs : List SynTree)
  | divT (a : SynTree) (pDenoms : Finset ℕ)
  | invUnit (a : SynTree) (cDenoms : Finset ℕ)
  | weierDivQ (f g : SynTree) (d : ℕ) (bOut cOut : ℕ) (sExtra : Finset ℕ)
  | weierDivR (f g : SynTree) (d j : ℕ) (bOut cOut : ℕ) (sExtra : Finset ℕ)
  | derivXi (i : ℕ) (a : SynTree)
  | derivT (a : SynTree) (pDenoms : Finset ℕ)

/-- Explicit structural-recursion Gevrey parameter extractor `(B(τ), C(τ), S(τ))` on annotated
`SynTree` expressions (Proposition 7.2(1)). -/
def synTreeBounds : SynTree → ℕ × ℕ × Finset ℕ
  | .constRat q => (0, 0, q.den.primeFactors)
  | .varT => (1, 0, ∅)
  | .varXi _ => (1, 0, ∅)
  | .expXi _ => (1, 1, ∅)
  | .add a b =>
      let (b1, c1, s1) := synTreeBounds a
      let (b2, c2, s2) := synTreeBounds b
      (max b1 b2, max c1 c2, s1 ∪ s2)
  | .mul a b =>
      let (b1, c1, s1) := synTreeBounds a
      let (b2, c2, s2) := synTreeBounds b
      (b1 + b2, max c1 c2, s1 ∪ s2)
  | .perm _ a => synTreeBounds a
  | .subst f hs =>
      let (bf, cf, sf) := synTreeBounds f
      let bh := hs.foldl (fun acc h => max acc (synTreeBounds h).1) 0
      let ch := hs.foldl (fun acc h => max acc (synTreeBounds h).2.1) 0
      let sh := hs.foldl (fun acc h => acc ∪ (synTreeBounds h).2.2) ∅
      (bh * (bf + 1), max cf ch, sf ∪ sh)
  | .divT a pDenoms =>
      let (ba, ca, sa) := synTreeBounds a
      (2 * ba, 2 * ca, sa ∪ pDenoms)
  | .invUnit a cDenoms =>
      let (ba, ca, sa) := synTreeBounds a
      (2 * ba, ca, sa ∪ cDenoms)
  | .weierDivQ f g _ bOut cOut sExtra =>
      let (bf, cf, sf) := synTreeBounds f
      let (bg, cg, sg) := synTreeBounds g
      (max bOut (max bf bg), max cOut (max cf cg), sf ∪ sg ∪ sExtra)
  | .weierDivR f g _ _ bOut cOut sExtra =>
      let (bf, cf, sf) := synTreeBounds f
      let (bg, cg, sg) := synTreeBounds g
      (max bOut (max bf bg), max cOut (max cf cg), sf ∪ sg ∪ sExtra)
  | .derivXi _ a => synTreeBounds a
  | .derivT a pDenoms =>
      let (ba, ca, sa) := synTreeBounds a
      (2 * ba, 2 * ca, sa ∪ pDenoms)

/-- Explicit prime threshold `P(τ) = max(2, max(S(τ)), C(τ) + 1)` on annotated `SynTree` expressions. -/
def synTreeThreshold (τ : SynTree) : ℕ :=
  let (_, c, s) := synTreeBounds τ
  max 2 (max (s.sup id) (c + 1))

/-- **Differential Ax–Schanuel Interface (`[Ax71, Thm 3]`, nonzero exponential specialization):**
Explicitly requires:
- Nonzero exponential values (`∀ i, y i ≠ 0`, since `y_i = exp(t a_i)` is a unit in `1 + 𝔪_L`);
- Strict positive rank `0 < k` (differential rank `1` for `d/dt`);
- `ℚ`-linear independence of `x_1, ..., x_k` modulo the constant field `C`. -/
structure DiffAxSchanuelInterface where
  L : Type
  ringL : CommRing L
  qLinIndepModConst : {k : ℕ} → (Fin k → L) → Prop
  isDiffExpPair : {k : ℕ} → (Fin k → L) → (Fin k → L) → Prop
  trdegOverC : {k : ℕ} → (Fin k → L) → (Fin k → L) → ℕ
  trdegOverCt : {k : ℕ} → (Fin k → L) → (Fin k → L) → ℕ
  trdeg_t_drop : ∀ {k : ℕ} (x y : Fin k → L), trdegOverC x y ≤ trdegOverCt x y + 1
  ax_diff_schanuel : ∀ {k : ℕ} (x y : Fin k → L),
    0 < k → (∀ i, y i ≠ 0) → isDiffExpPair x y → qLinIndepModConst x →
    k + 1 ≤ trdegOverC x y

/-- **`[CL17, Prop. 3.3.7 & Lemma 3.3.6]` Faithful-Flat Separated Extension Interface:**
Models unique separated `𝒲_exp^H`-expansion of Henselian coordinate-injection-compatible strict
`𝒲_exp`-models via an explicit extension relation `IsExtension : StrictModel → SeparatedModel → Prop`. -/
structure CL17SeparatedExtensionInterface where
  StrictModel : Type
  SeparatedModel : Type
  isHenselianStrict : StrictModel → Prop
  isCoordInjCompatStrict : StrictModel → Prop
  isHenselianSep : SeparatedModel → Prop
  isCoordInjCompatSep : SeparatedModel → Prop
  IsExtension : StrictModel → SeparatedModel → Prop
  expand : StrictModel → SeparatedModel
  expand_spec : ∀ M, isHenselianStrict M → isCoordInjCompatStrict M →
    IsExtension M (expand M) ∧ isHenselianSep (expand M) ∧ isCoordInjCompatSep (expand M)
  expand_unique : ∀ M S, isHenselianStrict M → isCoordInjCompatStrict M →
    IsExtension M S → S = expand M

/-- **Non-Circular Zero-Testing Interface for Theorem 7.3 (independent of `[OAI382]`):**
Packages the computable truncation verifier (Semi-algorithm A) and computable `s`-adic Hensel +
Nakayama certificate verifier (Semi-algorithm B, whose completeness consumes the `trdeg_{C(t)} ≥ k`
lower bound proved from `DiffAxSchanuelInterface`). Theorem 7.3 combines both via Mathlib's
`ComputablePred.computable_iff_re_compl_re'` to prove genuine `ComputablePred isZeroTree`. -/
structure WExpZeroTestSystem (axDiff : DiffAxSchanuelInterface) where
  isZeroTree : ℕ → Prop
  truncNonzero : ℕ → ℕ → Bool
  truncNonzero_comp : Computable₂ truncNonzero
  truncNonzero_iff : ∀ τ, ¬ isZeroTree τ ↔ ∃ k : ℕ, truncNonzero τ k = true
  henselCert : ℕ → ℕ → Bool
  henselCert_comp : Computable₂ henselCert
  henselCert_sound : ∀ τ c, henselCert τ c = true → isZeroTree τ
  henselCert_complete :
    (letI := axDiff.ringL
     ∀ {k : ℕ} (x y : Fin k → axDiff.L),
      (∀ i, y i ≠ 0) → axDiff.isDiffExpPair x y → axDiff.qLinIndepModConst x →
      k ≤ axDiff.trdegOverCt x y) →
    ∀ τ, isZeroTree τ → ∃ c : ℕ, henselCert τ c = true

/-! ## Section 5: Shared Coding, Separate-Block Analytic Structures, Thm 6.1 Consequence, & Thm 3
(Independent of `[OAI382]`) -/

/-- Shared syntactic language-coding maps embedding `ℒ_exp`, pure `RF`, and pure `VG` sentences
into `ℒ_𝒢` sentences across all models of the theory. -/
structure ExpLanguageCoding where
  embedExpToG : ℕ → ℕ
  interpRF : ℕ → ℕ
  interpVG : ℕ → ℕ

/-- Abstract separated analytic `𝒢`-structure on an equicharacteristic-`0` Henselian valued field
over a fixed language coding `lang`, with **arbitrary** value group `Γ` (discrete or non-discrete)
and **separate** permutation covariance and coordinate-injection compatibility in the closed
`ξ`-block (`Fin m`) and open `ρ`-block (`Fin n`). -/
structure EquicharZeroGStructure (lang : ExpLanguageCoding) where
  VF : Type
  RF : Type
  VG : Type
  satG : ℕ → Prop
  satExp : ℕ → Prop
  satRF : ℕ → Prop
  satVG : ℕ → Prop
  satExp_iff_satG : ∀ φ, satExp φ ↔ satG (lang.embedExpToG φ)
  satRF_iff_satG : ∀ ψ, satRF ψ ↔ satG (lang.interpRF ψ)
  satVG_iff_satG : ∀ χ, satVG χ ↔ satG (lang.interpVG χ)
  inValRing : VF → Prop
  inMaxIdeal : VF → Prop
  evalG : (m n : ℕ) → FormalMixedSeries m n → (Fin m → VF) → (Fin n → VF) → VF
  permSeries : {m n : ℕ} → Equiv.Perm (Fin m) → Equiv.Perm (Fin n) →
    FormalMixedSeries m n → FormalMixedSeries m n
  /-- Separate-block permutation covariance `σ_{m,n}(f^{π,τ})(x, y) = σ_{m,n}(f)(x∘π, y∘τ)`. -/
  perm_covariant : ∀ {m n : ℕ} (f : FormalMixedSeries m n)
    (π : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (x : Fin m → VF) (y : Fin n → VF),
    (∀ i, inValRing (x i)) → (∀ j, inMaxIdeal (y j)) →
    evalG m n (permSeries π τ f) x y = evalG m n f (x ∘ π) (y ∘ τ)
  embedSeries : {m' m n' n : ℕ} → (Fin m' ↪ Fin m) → (Fin n' ↪ Fin n) →
    FormalMixedSeries m' n' → FormalMixedSeries m n
  /-- Separate-block coordinate-injection compatibility (`Fin m' ↪ Fin m`, `Fin n' ↪ Fin n`). -/
  coord_inj_compat : ∀ {m' m n' n : ℕ} (f : FormalMixedSeries m' n')
    (ι1 : Fin m' ↪ Fin m) (ι2 : Fin n' ↪ Fin n)
    (x : Fin m → VF) (y : Fin n → VF),
    (∀ i, inValRing (x i)) → (∀ j, inMaxIdeal (y j)) →
    evalG m n (embedSeries ι1 ι2 f) x y = evalG m' n' f (x ∘ ι1) (y ∘ ι2)

/-- Finite Boolean combination of pure `RF`-sentences and pure `VG`-sentences
(sentence-level output of pure Denef–Pas relative quantifier elimination in Section 6). -/
inductive PureRFVGBool : Type
  | rfAtom (ψ : ℕ)
  | vgAtom (χ : ℕ)
  | neg (b : PureRFVGBool)
  | conj (b1 b2 : PureRFVGBool)
  | disj (b1 b2 : PureRFVGBool)

/-- Truth evaluation of a finite Boolean combination of pure `RF` and `VG` sentences. -/
def evalPureRFVGBool (satRF satVG : ℕ → Prop) : PureRFVGBool → Prop
  | .rfAtom ψ => satRF ψ
  | .vgAtom χ => satVG χ
  | .neg b => ¬ evalPureRFVGBool satRF satVG b
  | .conj b1 b2 => evalPureRFVGBool satRF satVG b1 ∧ evalPureRFVGBool satRF satVG b2
  | .disj b1 b2 => evalPureRFVGBool satRF satVG b1 ∨ evalPureRFVGBool satRF satVG b2

/-- **Non-Circular Denef–Pas Sentence-Level QE & Saturation Interface (Section 6, Thm 6.1 -> Thm 3):**
Quantifies over an indexed admissible family `Model` of equicharacteristic-`0` Henselian
`𝒢`-structures (with arbitrary value groups) and their `ℵ_1`-saturated Denef–Pas expansions
`PasModel` (with angular component `ac`). Does NOT assume AKE! Packages:
1. Sentence-level consequence of Theorem 6.1 (`qeTranslate : ℕ → PureRFVGBool`, reducing every
   `ℒ_𝒢`-sentence on all `PasModel`s to a finite Boolean combination of pure `RF` and `VG` sentences;
   full formula-level QE with free variables over both `(ℚ, {0})` and `(W_0, tW_0)` is proved in
   Section 6 of the paper);
2. `ℵ_1`-saturated elementary lifting `satLift : Model → PasModel` admitting an angular component.
From (1) and (2), `Theorem3_ExponentialAKE.lean` derives Theorem 3(1) for all `K, L : ake.Model`. -/
structure DenefPasAKEInterface (lang : ExpLanguageCoding) where
  /-- Indexed admissible family of equicharacteristic-`0` Henselian `𝒢`-structures. -/
  Model : Type
  struct : Model → EquicharZeroGStructure lang
  /-- Indexed family of Denef–Pas models `T_{Pas, 𝒢}` (with angular component `ac`). -/
  PasModel : Type
  toG : PasModel → EquicharZeroGStructure lang
  /-- Sentence-level consequence of Theorem 6.1 on `T_{Pas, 𝒢}`. -/
  qeTranslate : ℕ → PureRFVGBool
  qe_sound : ∀ (M : PasModel) (φ : ℕ),
    (toG M).satG φ ↔ evalPureRFVGBool (toG M).satRF (toG M).satVG (qeTranslate φ)
  /-- `ℵ_1`-saturated elementary extension admitting an angular component map `ac`
  (arbitrary torsion-free value group `Γ`). -/
  satLift : Model → PasModel
  satLift_elem_G : ∀ (K : Model) (φ : ℕ),
    (toG (satLift K)).satG φ ↔ (struct K).satG φ
  satLift_elem_RF : ∀ (K : Model) (ψ : ℕ),
    (toG (satLift K)).satRF ψ ↔ (struct K).satRF ψ
  satLift_elem_VG : ∀ (K : Model) (χ : ℕ),
    (toG (satLift K)).satVG χ ↔ (struct K).satVG χ

/-- **Ultraproduct & Uniformizer-Automorphism Interface for Theorem 3(2):**
Both `ultraQp u` (`K_𝒰 = ∏_{p ≥ 3} ℚ_p / 𝒰`) and `laurentFu u` (`𝔽_𝒰((t))`) belong to the
admissible family `ake.Model`, have identical residue-field theory and elementarily equivalent value
groups (`Γ_𝒰 ≡ ℤ`), and carry the continuous uniformizer-automorphism `Φ_ϖ` transfer for `ℒ_E`. -/
structure UltraproductTransferData (lang : ExpLanguageCoding)
    (ake : DenefPasAKEInterface lang) (U : Type) where
  ultraQp : U → ake.Model
  laurentFu : U → ake.Model
  rf_equiv : ∀ u ψ, (ake.struct (ultraQp u)).satRF ψ ↔ (ake.struct (laurentFu u)).satRF ψ
  vg_equiv : ∀ u χ, (ake.struct (ultraQp u)).satVG χ ↔ (ake.struct (laurentFu u)).satVG χ
  satLE_ultraQp : U → ℕ → Prop
  satLE_laurentFu : U → ℕ → Prop
  negLE : ℕ → ℕ
  satLE_ultraQp_neg : ∀ u θ, satLE_ultraQp u (negLE θ) ↔ ¬ satLE_ultraQp u θ
  satLE_laurentFu_neg : ∀ u θ, satLE_laurentFu u (negLE θ) ↔ ¬ satLE_laurentFu u θ
  univUnif : ℕ → ℕ
  laurent_unif_aut : ∀ u θ, satLE_laurentFu u θ → (ake.struct (laurentFu u)).satExp (univUnif θ)
  ultraQp_unif_inst : ∀ u θ, (ake.struct (ultraQp u)).satExp (univUnif θ) → satLE_ultraQp u θ

/-! ## Section 6: Effective `Σ_{exp-AKE}`, Theorem 4, Theorem 5(1), & `[Ax68]` (Independent of `[OAI382]`) -/

/-- **`[Ax68, Thm 8'' & Thm 13'']` Prime Finite Field Decision Interface:**
Uses genuine Mathlib `Computable` / `ComputablePred` on `ℕ`-coded pure ring sentences. -/
structure AxFiniteFieldInterface where
  fpHolds : ℕ → ℕ → Prop
  fpHolds_comp : ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ fpHolds s.1 s.2)
  ringNeg : ℕ → ℕ
  ringNeg_comp : Computable ringNeg
  fpHolds_neg : ∀ p Ψ, p.Prime → (fpHolds p (ringNeg Ψ) ↔ ¬ fpHolds p Ψ)
  cofiniteFp_comp :
    ComputablePred (fun Ψ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → fpHolds p Ψ)
  allFp_comp :
    ComputablePred (fun Ψ : ℕ => ∀ p : ℕ, p.Prime → fpHolds p Ψ)
  disjSmallChar : ℕ → ℕ → ℕ
  disjSmallChar_comp : Computable₂ disjSmallChar
  allFp_disjSmallChar_iff : ∀ Ψ N,
    (∀ p : ℕ, p.Prime → fpHolds p (disjSmallChar Ψ N)) ↔
    (∀ p : ℕ, p.Prime → N < p → fpHolds p Ψ)
  allChar0Pseudofinite : ℕ → Prop
  ax_thm8_pseudofinite : ∀ Ψ,
    allChar0Pseudofinite Ψ ↔ (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → fpHolds p Ψ)

/-- **Effective Asymptotic Theory `Σ_{exp-AKE}` Interface (Theorem 4 & Theorem 5(1)):**
Packages the computable derivation checker for `Σ_{exp-AKE}` (constructed in Section 7 from
Theorem 7.3's decidable zero-testing), semantic completeness from Section 7, computable syntax
threshold extractors (`M(pf)`, `max_j P(τ_j)`), and finite-derivation soundness on `ℳ_p` and
`k((t))`. All computability assumptions and conclusions use genuine Mathlib `Computable` /
`ComputablePred`. -/
structure AsymptoticExpAKESystem (axFF : AxFiniteFieldInterface) where
  qpExpHolds : ℕ → ℕ → Prop
  zpEpHolds : ℕ → ℕ → Prop
  expNeg : ℕ → ℕ
  expNeg_comp : Computable expNeg
  qpExpHolds_neg : ∀ p φ, p.Prime → (qpExpHolds p (expNeg φ) ↔ ¬ qpExpHolds p φ)
  zpNeg : ℕ → ℕ
  zpNeg_comp : Computable zpNeg
  zpEpHolds_neg : ∀ p φ, p.Prime → (zpEpHolds p (zpNeg φ) ↔ ¬ zpEpHolds p φ)
  transExpToPas : ℕ → ℕ
  transExpToPas_comp : Computable transExpToPas
  transZpToPas : ℕ → ℕ
  transZpToPas_comp : Computable transZpToPas
  isValidDeriv : ℕ → ℕ → ℕ → Bool
  isValidDeriv_comp : Computable (fun t : ℕ × ℕ × ℕ => isValidDeriv t.1 t.2.1 t.2.2)
  deriv_exists : ∀ φ : ℕ, ∃ Ψ pf : ℕ, isValidDeriv φ Ψ pf = true
  derivMaxChar : ℕ → ℕ
  derivMaxChar_comp : Computable derivMaxChar
  derivMaxTreeThreshold : ℕ → ℕ
  derivMaxTreeThreshold_comp : Computable derivMaxTreeThreshold
  sound_qp : ∀ φ Ψ pf p, p.Prime →
    max 2 (max (derivMaxChar pf) (derivMaxTreeThreshold pf)) < p →
    isValidDeriv (transExpToPas φ) Ψ pf = true →
    (qpExpHolds p φ ↔ axFF.fpHolds p Ψ)
  sound_zp : ∀ φ Ψ pf p, p.Prime →
    max 2 (max (derivMaxChar pf) (derivMaxTreeThreshold pf)) < p →
    isValidDeriv (transZpToPas φ) Ψ pf = true →
    (zpEpHolds p φ ↔ axFF.fpHolds p Ψ)
  Char0Field : Type
  fieldRingHolds : Char0Field → ℕ → Prop
  laurentExpHolds : Char0Field → ℕ → Prop
  sound_laurent : ∀ (k : Char0Field) (φ Ψ pf : ℕ),
    isValidDeriv (transExpToPas φ) Ψ pf = true →
    (laurentExpHolds k φ ↔ fieldRingHolds k Ψ)
  allPseudofiniteModelsHolds : ℕ → Prop
  sound_pseudofinite_models : ∀ φ Ψ pf,
    isValidDeriv (transExpToPas φ) Ψ pf = true →
    (allPseudofiniteModelsHolds φ ↔ axFF.allChar0Pseudofinite Ψ)

/-! ## Section 7: Local Algebra (Lemmas 2.2 & 2.4), Theorem 1, Theorem 2, & Theorem 5(2)
(`[OAI382]` APPEARS ONLY IN THIS SECTION AND IN THEOREMS 1, 2, AND 5(2)) -/

/-- **Two-Polynomial Galois Krasner Tower Interface (Lemma 2.2):**
Distinguishes `Q_n` (local splitting field `K_n`, local degree `d_n = [K_n : ℚ_p]`), `H_n` (monic
irreducible of degree `d_n` generating `𝒪_{K_n} = ℤ_p[β_n]`), and the global Galois splitting
field `F_n` of `Q_n · ∏_{j=1}^n H_j` of global degree `D_n = [F_n : ℚ]` (`d_n ≤ D_n`), with a
chosen `ℤ`-basis of the `G_n`-stable lattice `𝒪_{F_n}` on which `G_n` acts by matrices in
`GL_{D_n}(ℤ)` (no basis-permutation assumption). -/
structure KrasnerTowerData where
  polyQCode : ℕ → ℕ → ℕ
  polyHCode : ℕ → ℕ → ℕ
  polyQCode_comp : Computable₂ polyQCode
  polyHCode_comp : Computable₂ polyHCode
  localDeg : ℕ → ℕ → ℕ
  globalDeg : ℕ → ℕ → ℕ
  localDeg_comp : Computable₂ localDeg
  globalDeg_comp : Computable₂ globalDeg
  localDeg_pos : ∀ p n, p.Prime → 1 ≤ n → 1 ≤ localDeg p n
  local_le_global : ∀ p n, p.Prime → 1 ≤ n → localDeg p n ≤ globalDeg p n
  galoisOrder : ℕ → ℕ → ℕ
  galoisOrder_eq_localDeg : ∀ p n, p.Prime → 1 ≤ n → galoisOrder p n = localDeg p n
  actionMat : (p n : ℕ) → Fin (galoisOrder p n) → Matrix (Fin (globalDeg p n)) (Fin (globalDeg p n)) ℤ
  actionMat_det_unit : ∀ p n (σ : Fin (galoisOrder p n)),
    p.Prime → 1 ≤ n → IsUnit (actionMat p n σ).det

/-- Analytic implicit-function & real-analyticity interface for Lemma 2.4(1)
(the Cramer/adjugate tangential operator identity and the localized Nakayama prime-ideal
implication of Lemma 2.4(2) are proved unconditionally in `LocalAlgebraAdjugate.lean`). -/
structure IsolatedZeroAnalyticData (R : Type) [CommRing R] (N : ℕ) where
  A : Type
  ringA : CommRing A
  deriv : Fin N → A → A
  evalAt : A → R
  evalAt_zero : evalAt 0 = 0
  evalAt_add : ∀ f g, evalAt (f + g) = evalAt f + evalAt g
  evalAt_mul : ∀ f g, evalAt (f * g) = evalAt f * evalAt g
  graph_contradiction_of_rank_lt :
    ∀ (r : ℕ) (hr : r < N),
      (∃ (qs : Fin r → A),
        (∀ i, evalAt (qs i) = 0) ∧
        IsUnit (evalAt (Matrix.det (fun i j : Fin r =>
          deriv ⟨j.1, Nat.lt_trans j.2 hr⟩ (qs i)))) ∧
        (∀ (f : A) (t : Fin N), evalAt f = 0 →
          evalAt (Matrix.det (fun i j : Fin r =>
            deriv ⟨j.1, Nat.lt_trans j.2 hr⟩ (qs i)) * deriv t f -
            ∑ i : Fin r, ∑ s : Fin r,
              Matrix.adjugate (fun a b : Fin r =>
                deriv ⟨b.1, Nat.lt_trans b.2 hr⟩ (qs a)) i s *
              deriv t (qs s) * deriv ⟨i.1, Nat.lt_trans i.2 hr⟩ f) = 0)) →
      False
  exists_max_rank_tuple :
    ∃ (r : ℕ) (hr : r ≤ N) (qs : Fin r → A),
      (∀ i, evalAt (qs i) = 0) ∧
      IsUnit (evalAt (Matrix.det (fun i j : Fin r =>
        deriv ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ (qs i)))) ∧
      (∀ (f : A) (t : Fin N), evalAt f = 0 →
        evalAt (Matrix.det (fun i j : Fin r =>
          deriv ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ (qs i)) * deriv t f -
          ∑ i : Fin r, ∑ s : Fin r,
            Matrix.adjugate (fun a b : Fin r =>
              deriv ⟨b.1, Nat.lt_of_lt_of_le b.2 hr⟩ (qs a)) i s *
            deriv t (qs s) * deriv ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ f) = 0)

/-- **`[OAI382, Theorem A]` Full `p`-Adic Schanuel Theorem Interface on the Open Disk `𝒟_p`:**
Explicitly allows `z_i = 0 ∨ InOpenConvDisk p (val p (z_i))` (matching `𝒟_p` exactly, including `0`).
Referenced ONLY in Theorems 1, 2, and 5(2). -/
structure PadicSchanuelInterface where
  Cp : ℕ → Type
  zeroCp : (p : ℕ) → Cp p
  val : (p : ℕ) → Cp p → ℝ
  expP : (p : ℕ) → Cp p → Cp p
  qLinDim : {p n : ℕ} → (Fin n → Cp p) → ℕ
  trdegExp : {p n : ℕ} → (Fin n → Cp p) → ℕ
  padic_schanuel : ∀ (p n : ℕ) (z : Fin n → Cp p),
    p.Prime → (∀ i, z i = zeroCp p ∨ InOpenConvDisk p (val p (z i))) →
    qLinDim z ≤ trdegExp z

/-- **Theorem 1 Local `p`-Adic Decision System (Section 3):**
Packages the paper's uniform-in-`p` upgrade (Section 3, `c_2 = 4` at `p = 2` and `c_p = p` at
`p ≥ 3`) of Mariaule's fixed-prime effective strong model-completeness `[Mar17, Thm 9.5]`, the
Section 3 computable existential Hensel+Nakayama+Galois-descent verifier over `𝒪_{F_N}` (allowing
arbitrary positive `m_0 ≥ 1`, including `p ∣ m_0`, and consuming `schanuel.padic_schanuel` on `𝒟_p`
together with `tower`), and the effective first-order interpretation of any finite extension
`(K, exp_p|_{𝒟_K}, log_p|_{1+𝔪_K})` in `ℤ_{p,EC}`. -/
structure LocalPadicDecisionSystem
    (tower : KrasnerTowerData) (schanuel : PadicSchanuelInterface) where
  zpecHolds : ℕ → ℕ → Prop
  qpExpLogHolds : ℕ → ℕ → Prop
  qpExpHolds : ℕ → ℕ → Prop
  zpEpHolds : ℕ → ℕ → Prop
  zpecNeg : ℕ → ℕ
  zpecNeg_comp : Computable zpecNeg
  zpecHolds_neg : ∀ p φ, p.Prime → (zpecHolds p (zpecNeg φ) ↔ ¬ zpecHolds p φ)
  toExistential : ℕ → ℕ → ℕ
  toExistential_comp : Computable₂ toExistential
  isExistential : ℕ → Prop
  toExistential_isEx : ∀ p φ, p.Prime → isExistential (toExistential p φ)
  toExistential_iff : ∀ p φ, p.Prime → (zpecHolds p φ ↔ zpecHolds p (toExistential p φ))
  exCertCheck : ℕ → ℕ → ℕ → Bool
  exCertCheck_comp : Computable (fun t : ℕ × ℕ × ℕ => exCertCheck t.1 t.2.1 t.2.2)
  exCertCheck_sound : ∀ p ψ c, p.Prime → isExistential ψ →
    exCertCheck p ψ c = true → zpecHolds p ψ
  exCertCheck_complete :
    (∀ p n, p.Prime → 1 ≤ n →
      tower.localDeg p n ≤ tower.globalDeg p n ∧
      ∀ σ : Fin (tower.galoisOrder p n), IsUnit (tower.actionMat p n σ).det) →
    (∀ (p n : ℕ) (z : Fin n → schanuel.Cp p),
      p.Prime → (∀ i, z i = schanuel.zeroCp p ∨ InOpenConvDisk p (schanuel.val p (z i))) →
      schanuel.qLinDim z ≤ schanuel.trdegExp z) →
    ∀ p ψ, p.Prime → isExistential ψ → zpecHolds p ψ → ∃ c : ℕ, exCertCheck p ψ c = true
  interpQpExpLog : ℕ → ℕ → ℕ
  interpQpExpLog_comp : Computable₂ interpQpExpLog
  interpQpExpLog_iff : ∀ p φ, p.Prime → (qpExpLogHolds p φ ↔ zpecHolds p (interpQpExpLog p φ))
  interpQpExp : ℕ → ℕ → ℕ
  interpQpExp_comp : Computable₂ interpQpExp
  interpQpExp_iff : ∀ p φ, p.Prime → (qpExpHolds p φ ↔ zpecHolds p (interpQpExp p φ))
  interpZpEp : ℕ → ℕ → ℕ
  interpZpEp_comp : Computable₂ interpZpEp
  interpZpEp_iff : ∀ p φ, p.Prime → (zpEpHolds p φ ↔ zpecHolds p (interpZpEp p φ))
  FinExt : ℕ → Type
  finExtExpLogHolds : {p : ℕ} → FinExt p → ℕ → Prop
  interpFinExt : {p : ℕ} → FinExt p → ℕ → ℕ
  interpFinExt_comp : ∀ {p : ℕ} (K : FinExt p), Computable (interpFinExt K)
  interpFinExt_iff : ∀ {p : ℕ} (K : FinExt p) (φ : ℕ), p.Prime →
    (finExtExpLogHolds K φ ↔ zpecHolds p (interpFinExt K φ))

/-- **Theorem 2 `ℂ_p` Full-Disk & Closed-Subdisk System (Section 4):**
Uses strict open disk `𝒟_p` (`InOpenConvDisk`) and inclusive closed subdisk `𝒟_{p,γ}`
(`ValidSubdiskRadius p γ`), indexes finite tower levels by positive `1 ≤ n`, routes `𝒪_{K_n, exp}`
directly through Theorem 1, and models **formula-level** effective model-completeness with free
variables via an environment parameter `env : Env` (not sentence-only!). -/
structure CpFullDiskSystem
    (tower : KrasnerTowerData) (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel) (p : ℕ) where
  hp : Nat.Prime p
  /-- Sentence-level satisfaction in `𝒪_{p,exp}`, `𝒞_p` (strict open `𝒟_p`), and `𝒞_{p,γ}`
  (inclusive closed `𝒟_{p,γ}`). -/
  ocpExpHolds : ℕ → Prop
  cpOpenDiskHolds : ℕ → Prop
  cpClosedSubdiskHolds : (γ : ℚ) → ValidSubdiskRadius p γ → ℕ → Prop
  /-- Formula-level satisfaction with free-variable assignments (`Env`) for genuine effective
  model-completeness of `𝒪_{p,exp}`, `𝒞_p`, and `𝒞_{p,γ}`. -/
  EnvOcp : Type
  EnvCp : Type
  ocpFormulaHolds : ℕ → EnvOcp → Prop
  cpOpenFormulaHolds : ℕ → EnvCp → Prop
  cpClosedFormulaHolds : (γ : ℚ) → ValidSubdiskRadius p γ → ℕ → EnvCp → Prop
  /-- Finite-level valuation ring `𝒪_{K_n, exp}` (`1 ≤ n`) interpreted uniformly inside `ℤ_{p,EC}`. -/
  oknExpHolds : ℕ → ℕ → Prop
  interpOknToZpec : ℕ → ℕ → ℕ
  interpOknToZpec_comp : Computable₂ interpOknToZpec
  interpOknToZpec_iff : ∀ n ψ, 1 ≤ n → (oknExpHolds n ψ ↔ loc.zpecHolds p (interpOknToZpec n ψ))
  /-- `[Mar13, Thm 6.3.6]`: effective model-completeness of `𝒪_{p,exp}` (formulas & sentences). -/
  ocpNeg : ℕ → ℕ
  ocpNeg_comp : Computable ocpNeg
  ocpHolds_neg : ∀ φ, ocpExpHolds (ocpNeg φ) ↔ ¬ ocpExpHolds φ
  ocpToEx : ℕ → ℕ
  ocpToEx_comp : Computable ocpToEx
  isOcpEx : ℕ → Prop
  ocpToEx_isEx : ∀ φ, isOcpEx (ocpToEx φ)
  ocpToEx_iff : ∀ φ, ocpExpHolds φ ↔ ocpExpHolds (ocpToEx φ)
  ocpFormulaToEx : ℕ → ℕ
  ocpFormulaToEx_comp : Computable ocpFormulaToEx
  isOcpExFormula : ℕ → Prop
  ocpFormulaToEx_isEx : ∀ φ, isOcpExFormula (ocpFormulaToEx φ)
  ocpFormulaToEx_iff : ∀ φ env, ocpFormulaHolds φ env ↔ ocpFormulaHolds (ocpFormulaToEx φ) env
  /-- `[Mar13, Prop. 6.4.1]`: an existential `ℒ_{p,ring}`-sentence holds in `𝒪_{p,exp}` iff
  it holds in `𝒪_{K_n, exp}` for some positive tower level `n ≥ 1`. -/
  mar13_prop641 : ∀ ψ, isOcpEx ψ → (ocpExpHolds ψ ↔ ∃ n : ℕ, 1 ≤ n ∧ oknExpHolds n ψ)
  /-- Sentence-level & formula-level computable bi-interpretation (Lemma 2.1(2)) between
  `𝒪_{p,exp}`, `𝒞_p` (strict open `𝒟_p`), and `𝒞_{p,γ}` (inclusive closed `𝒟_{p,γ}`). -/
  transOpenToOcp : ℕ → ℕ
  transOpenToOcp_comp : Computable transOpenToOcp
  transOpenToOcp_iff : ∀ φ, cpOpenDiskHolds φ ↔ ocpExpHolds (transOpenToOcp φ)
  transOpenFormulaToOcp : ℕ → ℕ
  transOpenFormulaToOcp_comp : Computable transOpenFormulaToOcp
  transOcpExFormulaToOpenEx : ℕ → ℕ
  transOcpExFormulaToOpenEx_comp : Computable transOcpExFormulaToOpenEx
  isCpOpenExFormula : ℕ → Prop
  transOcpExFormulaToOpenEx_isEx : ∀ ψ, isOcpExFormula ψ →
    isCpOpenExFormula (transOcpExFormulaToOpenEx ψ)
  liftEnvOpen : EnvCp → EnvOcp
  transOpenFormulaToOcp_iff : ∀ φ env,
    cpOpenFormulaHolds φ env ↔ ocpFormulaHolds (transOpenFormulaToOcp φ) (liftEnvOpen env)
  transOcpExFormulaToOpenEx_iff : ∀ ψ env, isOcpExFormula ψ →
    (cpOpenFormulaHolds (transOcpExFormulaToOpenEx ψ) env ↔ ocpFormulaHolds ψ (liftEnvOpen env))
  transClosedToOcp : (γ : ℚ) → ValidSubdiskRadius p γ → ℕ → ℕ
  transClosedToOcp_comp : ∀ γ (hγ : ValidSubdiskRadius p γ), Computable (transClosedToOcp γ hγ)
  transClosedToOcp_iff : ∀ γ (hγ : ValidSubdiskRadius p γ) φ,
    cpClosedSubdiskHolds γ hγ φ ↔ ocpExpHolds (transClosedToOcp γ hγ φ)
  transClosedFormulaToOcp : (γ : ℚ) → ValidSubdiskRadius p γ → ℕ → ℕ
  transClosedFormulaToOcp_comp : ∀ γ (hγ : ValidSubdiskRadius p γ),
    Computable (transClosedFormulaToOcp γ hγ)
  transOcpExFormulaToClosedEx : (γ : ℚ) → ValidSubdiskRadius p γ → ℕ → ℕ
  transOcpExFormulaToClosedEx_comp : ∀ γ (hγ : ValidSubdiskRadius p γ),
    Computable (transOcpExFormulaToClosedEx γ hγ)
  isCpClosedExFormula : (γ : ℚ) → ValidSubdiskRadius p γ → ℕ → Prop
  transOcpExFormulaToClosedEx_isEx : ∀ γ (hγ : ValidSubdiskRadius p γ) ψ,
    isOcpExFormula ψ → isCpClosedExFormula γ hγ (transOcpExFormulaToClosedEx γ hγ ψ)
  liftEnvClosed : (γ : ℚ) → ValidSubdiskRadius p γ → EnvCp → EnvOcp
  transClosedFormulaToOcp_iff : ∀ γ (hγ : ValidSubdiskRadius p γ) φ env,
    cpClosedFormulaHolds γ hγ φ env ↔
      ocpFormulaHolds (transClosedFormulaToOcp γ hγ φ) (liftEnvClosed γ hγ env)
  transOcpExFormulaToClosedEx_iff : ∀ γ (hγ : ValidSubdiskRadius p γ) ψ env,
    isOcpExFormula ψ →
    (cpClosedFormulaHolds γ hγ (transOcpExFormulaToClosedEx γ hγ ψ) env ↔
      ocpFormulaHolds ψ (liftEnvClosed γ hγ env))

/-- Clean specification of Theorem 5(1)'s computable large-prime transfer `(8.1)` decoupling the
Section 8 uniform-all-primes assembly from the `[OAI382]`-free derivation of `(8.1)`. -/
structure LargePrimeTransferSpec (axFF : AxFiniteFieldInterface) where
  qpExpHolds : ℕ → ℕ → Prop
  zpEpHolds : ℕ → ℕ → Prop
  expNeg : ℕ → ℕ
  expNeg_comp : Computable expNeg
  qpExpHolds_neg : ∀ p φ, p.Prime → (qpExpHolds p (expNeg φ) ↔ ¬ qpExpHolds p φ)
  zpNeg : ℕ → ℕ
  zpNeg_comp : Computable zpNeg
  zpEpHolds_neg : ∀ p φ, p.Prime → (zpEpHolds p (zpNeg φ) ↔ ¬ zpEpHolds p φ)
  transferQp : ℕ → ℕ × ℕ
  transferQp_comp : Computable transferQp
  transferQp_ge : ∀ φ, 2 ≤ (transferQp φ).2
  transferQp_iff : ∀ φ p, p.Prime → (transferQp φ).2 < p →
    (qpExpHolds p φ ↔ axFF.fpHolds p (transferQp φ).1)
  transferZp : ℕ → ℕ × ℕ
  transferZp_comp : Computable transferZp
  transferZp_ge : ∀ φ, 2 ≤ (transferZp φ).2
  transferZp_iff : ∀ φ p, p.Prime → (transferZp φ).2 < p →
    (zpEpHolds p φ ↔ axFF.fpHolds p (transferZp φ).1)

end ExponentialAKE
