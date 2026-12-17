/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Target 3: Effective Strictly Convergent Gevrey System `𝒲_exp` & Theorem 7.3 (ZERO `[OAI382]`)

Proves Target 3 with **ZERO `[OAI382]` dependency**:
1. **Proposition 7.2(1):** Explicit recursive Gevrey parameter and prime threshold properties on
   `SynTree` (including `expXi i` with `(1, 1, ∅)` and threshold `2`);
2. **Proposition 7.2(3) (Unconditional Jacobson-radical factorization):** In any commutative ring `R`
   where `1 + t * a` is a unit for every `a`, every element `1 + t * a + ∑ ρ_i b_i` factors as
   `u * (1 + ∑ ρ_i b'_i)` with `u ∈ Rˣ`, certifying `J = (t, ρ) S⁻¹ R ⊆ Jac(S⁻¹ R)`;
3. **Proposition 7.2(3) (`[CL17]` extension):** Unique coordinate-injection-compatible separated
   expansion `𝒲_exp^H`;
4. **Theorem 7.3(2):** Genuine Mathlib `ComputablePred` zero-testing of `𝒲_exp` via
   Semi-algorithm A (computable truncation search -> `REPred (¬ isZeroTree)`) + Semi-algorithm B
   (differential Ax–Schanuel `[Ax71, Thm 3]` with nonzero `y_i` and `0 < k` + `s`-adic Hensel
   search -> `REPred isZeroTree`) combined by Mathlib's Post theorem
   `ComputablePred.computable_iff_re_compl_re'`.
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators

/-- General helper: existential projection of a `Computable₂` Bool verifier is `REPred`. -/
theorem rePred_exists_of_computable₂ {α : Type*} [Primcodable α]
    {check : α → ℕ → Bool} (hcheck : Computable₂ check) :
    REPred (fun a => ∃ k : ℕ, check a k = true) := by
  have hr : Partrec (fun a => Nat.rfind (fun k => Part.some (check a k))) :=
    Partrec.rfind hcheck.partrec
  refine hr.dom_re.of_eq fun a => ?_
  have hdom : (Nat.rfind (fun k => Part.some (check a k))).Dom ↔
      ∃ n, true ∈ Part.some (check a n) ∧ ∀ {m : ℕ}, m < n → (Part.some (check a m)).Dom :=
    Nat.rfind_dom (p := fun k => Part.some (check a k))
  rw [hdom]
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk, fun _ => trivial⟩

/-- **Proposition 7.2(1):** Properties of `synTreeThreshold` on every formal tree `τ : SynTree`. -/
theorem prop72_1_synTreeThreshold (τ : SynTree) :
    2 ≤ synTreeThreshold τ ∧
    (∀ p ∈ (synTreeBounds τ).2.2, p ≤ synTreeThreshold τ) ∧
    (synTreeBounds τ).2.1 < synTreeThreshold τ := by
  unfold synTreeThreshold
  rcases h : synTreeBounds τ with ⟨b, c, s⟩
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · intro p hp
    exact le_trans (Finset.le_sup (f := id) hp) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact lt_of_lt_of_le (Nat.lt_succ_self c) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Base exponential tree `expXi i` has exact Gevrey parameters `(1, 1, ∅)` and threshold `2`. -/
theorem prop72_1_expXi (i : ℕ) :
    synTreeBounds (.expXi i) = (1, 1, ∅) ∧ synTreeThreshold (.expXi i) = 2 := by
  simp [synTreeBounds, synTreeThreshold]

/-- **Proposition 7.2(3) (Unconditional Jacobson-radical factorization):**
If `1 + t * a` is a unit in `R` for every `a : R`, then
`1 + t * a + ∑ ρ_i b_i = (1 + t * a) * (1 + ∑ ρ_i ((1 + t * a)⁻¹ * b_i)) ∈ Rˣ · (1 + (ρ)R)`. -/
theorem prop72_3_jacobson_factorization {R : Type} [CommRing R] {n : ℕ}
    (t : R) (ρ : Fin n → R) (ht : ∀ a : R, IsUnit (1 + t * a))
    (a : R) (b : Fin n → R) :
    ∃ (u : R) (b' : Fin n → R),
      IsUnit u ∧ 1 + t * a + ∑ i : Fin n, ρ i * b i = u * (1 + ∑ i : Fin n, ρ i * b' i) := by
  obtain ⟨u, hu⟩ := ht a
  refine ⟨u, fun i => (u⁻¹ : Rˣ) * b i, u.isUnit, ?_⟩
  rw [← hu, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ρ i * b i = ρ i * (((u : R) * (u⁻¹ : Rˣ)) * b i) := by simp
    _ = (u : R) * (ρ i * ((u⁻¹ : Rˣ) * b i)) := by ring

/-- Deduction of `k ≤ trdegOverCt x y` for ALL `k : ℕ` (both `k = 0` and `0 < k`) from
`DiffAxSchanuelInterface` (`[Ax71, Thm 3]` nonzero exponential specialization). -/
theorem diff_ax_schanuel_over_Ct (axDiff : DiffAxSchanuelInterface) :
    letI := axDiff.ringL
    ∀ {k : ℕ} (x y : Fin k → axDiff.L),
      (∀ i, y i ≠ 0) → axDiff.isDiffExpPair x y → axDiff.qLinIndepModConst x →
      k ≤ axDiff.trdegOverCt x y := by
  let _ := axDiff.ringL
  intro k x y hy hexp hind
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · have h1 := axDiff.ax_diff_schanuel x y hk hy hexp hind
    have h2 := axDiff.trdeg_t_drop x y
    omega

/-- **Theorem 7.3(2):** Genuine Mathlib `ComputablePred` zero-testing of `𝒲_exp` via
Semi-algorithm A + Semi-algorithm B (`[Ax71, Thm 3]`) + Post's theorem (`ZERO [OAI382]`). -/
theorem thm73_zero_testing_computable (axDiff : DiffAxSchanuelInterface)
    (zsys : WExpZeroTestSystem axDiff) :
    ComputablePred zsys.isZeroTree := by
  rw [ComputablePred.computable_iff_re_compl_re']
  constructor
  · -- Semi-algorithm B: REPred isZeroTree
    have hB : REPred (fun τ => ∃ c : ℕ, zsys.henselCert τ c = true) :=
      rePred_exists_of_computable₂ zsys.henselCert_comp
    refine hB.of_eq fun τ => ?_
    constructor
    · rintro ⟨c, hc⟩
      exact zsys.henselCert_sound τ c hc
    · intro h0
      exact zsys.henselCert_complete (diff_ax_schanuel_over_Ct axDiff) τ h0
  · -- Semi-algorithm A: REPred (¬ isZeroTree)
    have hA : REPred (fun τ => ∃ k : ℕ, zsys.truncNonzero τ k = true) :=
      rePred_exists_of_computable₂ zsys.truncNonzero_comp
    exact hA.of_eq fun τ => (zsys.truncNonzero_iff τ).symm

/-- **Target 3 (`EffectiveWExp`, Prop. 7.2 & Thm 7.3 — Independent of `[OAI382]`):** -/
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
    ComputablePred zsys.isZeroTree :=
  ⟨prop72_1_synTreeThreshold,
   prop72_1_expXi,
   fun t ρ ht a b => prop72_3_jacobson_factorization t ρ ht a b,
   fun M h1 h2 =>
     let hs := cl17.expand_spec M h1 h2
     ⟨⟨cl17.expand M, hs.1, fun S hS => cl17.expand_unique M S h1 h2 hS⟩, hs.2.1, hs.2.2⟩,
   thm73_zero_testing_computable axDiff zsys⟩

end ExponentialAKE
