/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Section 2: Torsion-Free Convergence Disks and Full-Disk Interdefinability (Lemma 2.1)

This module proves Lemma 2.1 of *One Algorithm Decides p-Adic Exponential Fields Across All Primes*
(independent of `[OAI382]`):
1. Unconditional numerical scaling margin for `c_p` (`c_2 = 4` with `v_2(4) = 2 > 1/(2 - 1)`;
   `c_p = p` with `v_p(p) = 1 > 1/(p - 1)` for `p ≥ 3`) and unconditional binomial `p`-th power
   valuation recurrence reaching `InOpenConvDisk p` within `logBoostSteps p e` steps;
2. Lemma 2.1(1): Over any `ValuedExpDiskModel p` (given the cyclotomic `p`-power root valuation
   bound and prime-to-`p` separability), strict torsion-freeness of `1 + 𝒟_K` for every positive
   integer `m_0 ≥ 1` (including `p ∣ m_0`);
3. Lemma 2.1(2): Over any `ValuedExpDiskModel p`, exact full-disk equivalence `exp_p ↔ E_p` on
   the strict open disk `𝒟_K` and `N`-step reverse equivalence for every admissible inclusive
   closed subdisk `𝒟_{p,γ} ∩ K` (`γ > 1/(p - 1)`), including the explicit scaled-argument
   closed-subdisk valuation bound;
4. Lemma 2.1(3): Over any `FiniteExtExpLogModel p e` (given the discrete lower bound `1/e`,
   binomial `p`-th power step, and `log_p` homomorphism laws), `m_K`-step power boosting
   `(1 + y)^{p^{m_K}} ∈ 1 + 𝒟_K` and exact `log_p|_{1 + 𝔪_K}` equivalence (whereas on `ℂ_p`,
   `log_p` exists on `1 + 𝔪_{ℂ_p}` with infinite torsion kernel `μ_{p^∞}`, so uniform finite
   boosting and full-log decidability are excluded from Theorem 2);
5. Arbitrary positive `m_0 ≥ 1` unique root elimination in `1 + 𝒟_K` (used in Section 3).
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators

/-! ### Part 1: Exact `c_p` Scaling Margin -/

theorem expScale_margin (p : ℕ) (hp : p.Prime) :
    (p = 2 → expScale p = 4 ∧ expScaleVal p = 2) ∧
    (3 ≤ p → expScale p = p ∧ expScaleVal p = 1) ∧
    InOpenConvDisk p (expScaleVal p : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp2
    subst hp2
    simp [expScale, expScaleVal]
  · intro hp3
    have hne : p ≠ 2 := by omega
    simp [expScale, expScaleVal, hne]
  · by_cases hp2 : p = 2
    · subst hp2
      simp [InOpenConvDisk, expScaleVal]
      norm_num
    · have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        omega
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      simp only [InOpenConvDisk, expScaleVal, hp2, ↓reduceIte, Nat.cast_one]
      rw [div_lt_iff₀ hden]
      linarith

/-! ### Part 2: Torsion-Freeness of `1 + 𝒟_K` Over `ValuedExpDiskModel` (Lemma 2.1(1)) -/

theorem onePlusDisk_one {p : ℕ} (M : ValuedExpDiskModel p) :
    letI := M.ringK
    M.inOnePlusDisk 1 := by
  let _ := M.ringK
  rw [M.inOnePlusDisk_iff, sub_self]
  exact M.inDisk_zero

theorem onePlusDisk_pow {p : ℕ} (M : ValuedExpDiskModel p) :
    letI := M.ringK
    ∀ (u : M.K) (n : ℕ), M.inOnePlusDisk u → M.inOnePlusDisk (u ^ n) := by
  let _ := M.ringK
  intro u n hu
  induction n with
  | zero =>
    rw [pow_zero]
    exact onePlusDisk_one M
  | succ k ih =>
    rw [pow_succ]
    exact M.onePlusDisk_mul _ _ ih hu

theorem onePlusDisk_torsion_free {p : ℕ} (M : ValuedExpDiskModel p) :
    letI := M.ringK
    ∀ (ζ : M.K) (m0 : ℕ), 1 ≤ m0 → M.inOnePlusDisk ζ → ζ ^ m0 = 1 → ζ = 1 := by
  let _ := M.ringK
  intro ζ m0 hm0 hζ hpow
  have hm0_ne : m0 ≠ 0 := by omega
  set k : ℕ := m0.factorization p
  set ℓ : ℕ := m0 / p ^ k
  have hdvd : p ^ k ∣ m0 := Nat.ordProj_dvd m0 p
  have hmul : p ^ k * ℓ = m0 := Nat.mul_div_cancel' hdvd
  have hℓ_pos : 1 ≤ ℓ := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, mul_zero] at hmul
    exact hm0_ne hmul.symm
  have hcop : Nat.Coprime p ℓ := by
    rw [M.hp.coprime_iff_not_dvd]
    intro hdvd_p
    have hpow_dvd : p ^ (k + 1) ∣ m0 := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hdvd_p
    have hle : k + 1 ≤ m0.factorization p := (M.hp.pow_dvd_iff_le_factorization hm0_ne).1 hpow_dvd
    omega
  have hη_disk : M.inOnePlusDisk (ζ ^ (p ^ k)) := onePlusDisk_pow M ζ (p ^ k) hζ
  have hη_max : M.inMaxIdeal (ζ ^ (p ^ k) - 1) :=
    M.disk_subset_maxIdeal _ ((M.inOnePlusDisk_iff _).1 hη_disk)
  have hη_pow : (ζ ^ (p ^ k)) ^ ℓ = 1 := by
    rw [← pow_mul, hmul, hpow]
  have hη_one : ζ ^ (p ^ k) = 1 :=
    M.coprime_root_trivial (ζ ^ (p ^ k)) ℓ hℓ_pos hcop hη_max hη_pow
  by_cases hk : k = 0
  · rw [hk, pow_zero, pow_one] at hη_one
    exact hη_one
  · have hk_pos : 1 ≤ k := by omega
    by_contra hζ_ne
    have hnot_open := M.p_power_root_val_le ζ k hk_pos hζ_ne hη_one
    have hdisk : M.inDisk (ζ - 1) := (M.inOnePlusDisk_iff ζ).1 hζ
    rcases (M.inDisk_spec (ζ - 1)).1 hdisk with hsub0 | hopen
    · exact hζ_ne (sub_eq_zero.1 hsub0)
    · exact hnot_open hopen

/-! ### Part 5: Arbitrary Positive `m_0 ≥ 1` Unique Root Elimination in `1 + 𝒟_K` -/

theorem onePlusDisk_pow_inj {p : ℕ} (M : ValuedExpDiskModel p) :
    letI := M.ringK
    ∀ (w1 w2 : M.K) (m0 : ℕ), 1 ≤ m0 →
      M.inOnePlusDisk w1 → M.inOnePlusDisk w2 → w1 ^ m0 = w2 ^ m0 → w1 = w2 := by
  let _ := M.ringK
  intro w1 w2 m0 hm0 hw1 hw2 hpow
  rcases M.onePlusDisk_inv w2 hw2 with ⟨w2', hw2', hmul⟩
  have hζ_disk : M.inOnePlusDisk (w1 * w2') := M.onePlusDisk_mul w1 w2' hw1 hw2'
  have hζ_pow : (w1 * w2') ^ m0 = 1 := by
    rw [mul_pow, hpow, ← mul_pow, hmul, one_pow]
  have hζ_one : w1 * w2' = 1 := onePlusDisk_torsion_free M (w1 * w2') m0 hm0 hζ_disk hζ_pow
  calc
    w1 = w1 * 1 := (mul_one w1).symm
    _ = w1 * (w2 * w2') := by rw [hmul]
    _ = (w1 * w2') * w2 := by ring
    _ = 1 * w2 := by rw [hζ_one]
    _ = w2 := one_mul w2

/-! ### Part 3: Full-Disk and Closed-Subdisk Interdefinability (Lemma 2.1(2)) -/

theorem expP_nsmul_eq_pow {p : ℕ} (M : ValuedExpDiskModel p) :
    letI := M.ringK
    ∀ (n : ℕ) (z : M.K), M.inDisk z → M.expP ((n : M.K) * z) = (M.expP z) ^ n := by
  let _ := M.ringK
  intro n z hz
  induction n with
  | zero =>
    simp [M.expP_zero]
  | succ k ih =>
    have hadd : (((k + 1 : ℕ) : M.K) * z) = (k : M.K) * z + z := by
      push_cast
      ring
    rw [hadd, M.expP_add _ _ (M.inDisk_nsmul k z hz) hz, ih, pow_succ]

theorem fullDisk_interdefinability {p : ℕ} (M : ValuedExpDiskModel p) :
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
            (M.inOnePlusDisk w ∧ w ^ (p ^ N) = M.expP (((p ^ N * expScale p : ℕ) : M.K) * x)))) := by
  let _ := M.ringK
  have hscale_pos : 1 ≤ expScale p := by
    by_cases hp2 : p = 2
    · simp [expScale, hp2]
    · have h2 := M.hp.two_le
      simp [expScale, hp2]
      omega
  refine ⟨?_, ?_⟩
  · intro z w
    constructor
    · rintro ⟨hz, rfl⟩
      have hring : M.inRing z := M.maxIdeal_subset_ring z (M.disk_subset_maxIdeal z hz)
      refine ⟨hz, M.expP_maps_disk z hz, ?_⟩
      rw [M.Ep_def z hring, expP_nsmul_eq_pow M (expScale p) z hz]
    · rintro ⟨hz, hw, hpow⟩
      have hring : M.inRing z := M.maxIdeal_subset_ring z (M.disk_subset_maxIdeal z hz)
      have hEp : M.Ep z = (M.expP z) ^ (expScale p) := by
        rw [M.Ep_def z hring, expP_nsmul_eq_pow M (expScale p) z hz]
      rw [hEp] at hpow
      exact ⟨hz, onePlusDisk_pow_inj M w (M.expP z) (expScale p) hscale_pos hw
        (M.expP_maps_disk z hz) hpow⟩
  · intro γ _hγ
    set N : ℕ := Nat.ceil (γ : ℝ)
    have hN_closed : InClosedSubdisk γ ((expScaleVal p : ℝ) + (N : ℝ)) := by
      simp only [InClosedSubdisk]
      have hceil : (γ : ℝ) ≤ (N : ℝ) := Nat.le_ceil (γ : ℝ)
      have hnonneg : (0 : ℝ) ≤ (expScaleVal p : ℝ) := Nat.cast_nonneg _
      linarith
    refine ⟨N, hN_closed, ?_⟩
    intro x w hx
    have hval_in_closed :
        (((p ^ N * expScale p : ℕ) : M.K) * x) = 0 ∨
          InClosedSubdisk γ (M.val (((p ^ N * expScale p : ℕ) : M.K) * x)) := by
      rcases M.val_pow_scale_ge N x hx with h0 | hge
      · exact Or.inl h0
      · exact Or.inr (le_trans hN_closed hge)
    refine ⟨hval_in_closed, ?_⟩
    have hscale_disk : M.inDisk ((expScale p : M.K) * x) := M.scale_maps_ring_to_disk x hx
    have hEp_onePlus : M.inOnePlusDisk (M.Ep x) := by
      rw [M.Ep_def x hx]
      exact M.expP_maps_disk _ hscale_disk
    have hEp_pow :
        (M.Ep x) ^ (p ^ N) = M.expP (((p ^ N * expScale p : ℕ) : M.K) * x) := by
      rw [M.Ep_def x hx, ← expP_nsmul_eq_pow M (p ^ N) ((expScale p : M.K) * x) hscale_disk]
      congr 1
      push_cast
      ring
    have hpN_pos : 1 ≤ p ^ N := Nat.one_le_pow N p M.hp.pos
    constructor
    · rintro rfl
      exact ⟨hEp_onePlus, hEp_pow⟩
    · rintro ⟨hw, hpow⟩
      rw [← hEp_pow] at hpow
      exact onePlusDisk_pow_inj M w (M.Ep x) (p ^ N) hpN_pos hw hEp_onePlus hpow

/-! ### Part 4: Binomial `p`-th Power Valuation Boosting & `log_p|_{1 + 𝔪_K}` (Lemma 2.1(3)) -/

theorem binomValStep_mono {p : ℕ} {a b : ℝ} (hab : a ≤ b) :
    binomValStep p a ≤ binomValStep p b := by
  simp only [binomValStep]
  exact min_le_min (by linarith) (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg p))

theorem binomValIter_succ_right (p : ℕ) :
    ∀ (k : ℕ) (α : ℝ), binomValIter p (k + 1) α = binomValStep p (binomValIter p k α) := by
  intro k
  induction k with
  | zero =>
    intro α
    rfl
  | succ n ih =>
    intro α
    simpa [binomValIter] using ih (binomValStep p α)

theorem binomValStep_preserves_openDisk {p : ℕ} (hp : p.Prime) {x : ℝ}
    (hx : InOpenConvDisk p x) : InOpenConvDisk p (binomValStep p x) := by
  simp only [InOpenConvDisk, binomValStep] at hx ⊢
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hx_pos : (0 : ℝ) < x := lt_trans (div_pos zero_lt_one hden) hx
  exact lt_min (by linarith) (by nlinarith)

theorem binomValIter_preserves_openDisk {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) {x : ℝ}, InOpenConvDisk p x → InOpenConvDisk p (binomValIter p k x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact hx
  | succ n ih =>
    intro x hx
    exact ih (binomValStep_preserves_openDisk hp hx)

theorem binomValIter_dichotomy {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (x : ℝ), 0 ≤ x →
      InOpenConvDisk p (binomValIter p k x) ∨ (p : ℝ) ^ k * x ≤ binomValIter p k x := by
  intro k
  induction k with
  | zero =>
    intro x _hx
    right
    simp [binomValIter]
  | succ n ih =>
    intro x hx
    rw [binomValIter_succ_right]
    rcases ih x hx with hopen | hge
    · left
      exact binomValStep_preserves_openDisk hp hopen
    · by_cases hy : InOpenConvDisk p (binomValIter p n x)
      · left
        exact binomValStep_preserves_openDisk hp hy
      · right
        simp only [InOpenConvDisk, not_lt] at hy
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hmul_le : ((p : ℝ) - 1) * binomValIter p n x ≤ 1 := by
          have := (le_div_iff₀ hden).1 hy
          linarith
        have hstep : binomValStep p (binomValIter p n x) = (p : ℝ) * binomValIter p n x := by
          simp only [binomValStep]
          exact min_eq_right (by linarith)
        rw [hstep, pow_succ]
        nlinarith

theorem binomValIter_logBoostSteps_inOpenDisk {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    InOpenConvDisk p (binomValIter p (logBoostSteps p e) ((1 : ℝ) / (e : ℝ))) := by
  set rK : ℕ := ramifiedDiskThreshold p e
  set t : ℕ := Nat.clog p rK
  have hpm1_pos : 0 < p - 1 := by
    have := hp.two_le
    omega
  have he_lt : e < (p - 1) * rK := by
    have hmod : e % (p - 1) < p - 1 := Nat.mod_lt e hpm1_pos
    have hdiv : (p - 1) * (e / (p - 1)) + e % (p - 1) = e := Nat.div_add_mod e (p - 1)
    dsimp [rK, ramifiedDiskThreshold]
    rw [mul_add, mul_one]
    omega
  have hrK_le : rK ≤ p ^ t := Nat.le_pow_clog hp.one_lt rK
  have he_lt_pow : e < (p - 1) * (p ^ t) := lt_of_lt_of_le he_lt (Nat.mul_le_mul_left (p - 1) hrK_le)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hcast : (e : ℝ) < ((p : ℝ) - 1) * ((p : ℝ) ^ t) := by
    have h1 : (e : ℝ) < (((p - 1) * (p ^ t) : ℕ) : ℝ) := by exact_mod_cast he_lt_pow
    have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    simpa [Nat.cast_mul, Nat.cast_pow, h2] using h1
  have hpow_gt : (1 : ℝ) / ((p : ℝ) - 1) < (p : ℝ) ^ t * ((1 : ℝ) / (e : ℝ)) := by
    rw [div_lt_iff₀ hden]
    have : ((p : ℝ) - 1) * ((p : ℝ) ^ t * ((1 : ℝ) / (e : ℝ))) =
        (((p : ℝ) - 1) * (p : ℝ) ^ t) / (e : ℝ) := by ring
    rw [mul_comm, this, lt_div_iff₀ he_pos]
    linarith
  have ht_open : InOpenConvDisk p (binomValIter p t ((1 : ℝ) / (e : ℝ))) := by
    rcases binomValIter_dichotomy hp t ((1 : ℝ) / (e : ℝ)) (by positivity) with hopen | hge
    · exact hopen
    · exact lt_of_lt_of_le hpow_gt hge
  have hadd_iter :
      ∀ (a b : ℕ) (x : ℝ), binomValIter p (a + b) x = binomValIter p b (binomValIter p a x) := by
    intro a b
    induction b with
    | zero => intro x; simp [binomValIter]
    | succ k ih =>
      intro x
      rw [← Nat.add_assoc, binomValIter_succ_right, binomValIter_succ_right, ih]
  rw [logBoostSteps, hadd_iter]
  exact binomValIter_preserves_openDisk hp _ ht_open

theorem onePlusMax_pow {p e : ℕ} (M : FiniteExtExpLogModel p e) :
    letI := M.ringK
    ∀ (u : M.K) (n : ℕ), M.inOnePlusMax u → M.inOnePlusMax (u ^ n) := by
  let _ := M.ringK
  intro u n hu
  induction n with
  | zero =>
    rw [pow_zero, M.inOnePlusMax_iff, sub_self]
    exact M.disk_subset_maxIdeal 0 M.inDisk_zero
  | succ k ih =>
    rw [pow_succ]
    exact M.onePlusMax_mul _ _ ih hu

theorem logP_pow {p e : ℕ} (M : FiniteExtExpLogModel p e) :
    letI := M.ringK
    ∀ (u : M.K) (n : ℕ), M.inOnePlusMax u → M.logP (u ^ n) = (n : M.K) * M.logP u := by
  let _ := M.ringK
  intro u n hu
  induction n with
  | zero =>
    simp [M.logP_one]
  | succ k ih =>
    rw [pow_succ, M.logP_mul _ _ (onePlusMax_pow M u k hu) hu, ih]
    push_cast
    ring

theorem p_pow_mul_inj {p e : ℕ} (M : FiniteExtExpLogModel p e) :
    letI := M.ringK
    ∀ (k : ℕ) (x y : M.K),
      ((p ^ k : ℕ) : M.K) * x = ((p ^ k : ℕ) : M.K) * y → x = y := by
  let _ := M.ringK
  intro k
  induction k with
  | zero =>
    intro x y h
    simpa using h
  | succ n ih =>
    intro x y h
    apply ih
    apply M.p_mul_inj
    have h' : ((p ^ (n + 1) : ℕ) : M.K) = (p : M.K) * ((p ^ n : ℕ) : M.K) := by
      rw [pow_succ, mul_comm]
      push_cast
      rfl
    rw [h', mul_assoc, mul_assoc] at h
    exact h

theorem logP_maps_onePlusDisk_to_disk {p e : ℕ} (M : FiniteExtExpLogModel p e) :
    letI := M.ringK
    ∀ (w : M.K), M.inOnePlusDisk w → M.inDisk (M.logP w) := by
  let _ := M.ringK
  intro w hw
  by_contra hnd
  have hexp0 : M.expP (M.logP w) = 0 := M.expP_outside _ hnd
  have hw0 : w = 0 := by
    rw [← M.expP_logP w hw, hexp0]
  rcases M.onePlusDisk_inv w hw with ⟨w', _, hmul⟩
  rw [hw0, zero_mul] at hmul
  have hlog0 : M.logP w = 0 := by
    calc
      M.logP w = M.logP w * 1 := (mul_one _).symm
      _ = M.logP w * 0 := by rw [← hmul]
      _ = 0 := mul_zero _
  rw [hlog0] at hnd
  exact hnd M.inDisk_zero

theorem finiteExt_power_boost_and_logP {p e : ℕ} (M : FiniteExtExpLogModel p e) :
    letI := M.ringK
    (∀ u : M.K, M.inOnePlusMax u → M.inOnePlusDisk (u ^ (p ^ logBoostSteps p e))) ∧
    (∀ u v : M.K,
      (M.inOnePlusMax u ∧ v = M.logP u) ↔
        (M.inOnePlusMax u ∧ M.inDisk (((p ^ logBoostSteps p e : ℕ) : M.K) * v) ∧
          M.expP (((p ^ logBoostSteps p e : ℕ) : M.K) * v) = u ^ (p ^ logBoostSteps p e))) := by
  let _ := M.ringK
  have hiter_val :
      ∀ (u : M.K), M.inOnePlusMax u → ∀ k : ℕ,
        M.inMaxIdeal (u ^ (p ^ k) - 1) ∧
        (u ^ (p ^ k) - 1 = 0 ∨ binomValIter p k ((1 : ℝ) / (e : ℝ)) ≤ M.val (u ^ (p ^ k) - 1)) := by
    intro u hu k
    induction k with
    | zero =>
      rw [pow_zero, pow_one]
      have hmax : M.inMaxIdeal (u - 1) := (M.inOnePlusMax_iff u).1 hu
      refine ⟨hmax, ?_⟩
      by_cases h0 : u - 1 = 0
      · exact Or.inl h0
      · exact Or.inr (M.maxIdeal_val_ge (u - 1) hmax h0)
    | succ n ih =>
      rcases ih with ⟨hmax_n, hval_n⟩
      have hpow_eq : u ^ (p ^ (n + 1)) - 1 = (1 + (u ^ (p ^ n) - 1)) ^ p - 1 := by
        rw [add_sub_cancel, pow_succ, pow_mul]
      rw [hpow_eq]
      refine ⟨M.pow_p_preserves_max _ hmax_n, ?_⟩
      rcases hval_n with h0 | hle
      · left
        rw [h0, add_zero, one_pow, sub_self]
      · rcases M.pow_p_val_step (u ^ (p ^ n) - 1) hmax_n with h0' | hstep
        · exact Or.inl h0'
        · right
          rw [binomValIter_succ_right]
          exact le_trans (binomValStep_mono hle) hstep
  have hboost : ∀ u : M.K, M.inOnePlusMax u → M.inOnePlusDisk (u ^ (p ^ logBoostSteps p e)) := by
    intro u hu
    rw [M.inOnePlusDisk_iff]
    rcases (hiter_val u hu (logBoostSteps p e)).2 with h0 | hle
    · rw [h0]
      exact M.inDisk_zero
    · rw [M.inDisk_spec]
      right
      exact lt_of_lt_of_le (binomValIter_logBoostSteps_inOpenDisk M.hp M.he) hle
  refine ⟨hboost, ?_⟩
  intro u v
  set mK : ℕ := logBoostSteps p e
  constructor
  · rintro ⟨hu, rfl⟩
    have hboost_u : M.inOnePlusDisk (u ^ (p ^ mK)) := hboost u hu
    have hlog_eq : ((p ^ mK : ℕ) : M.K) * M.logP u = M.logP (u ^ (p ^ mK)) :=
      (logP_pow M u (p ^ mK) hu).symm
    refine ⟨hu, ?_, ?_⟩
    · rw [hlog_eq]
      exact logP_maps_onePlusDisk_to_disk M _ hboost_u
    · rw [hlog_eq]
      exact M.expP_logP _ hboost_u
  · rintro ⟨hu, hdisk, hexp⟩
    refine ⟨hu, ?_⟩
    have hlog_lhs : M.logP (M.expP (((p ^ mK : ℕ) : M.K) * v)) = ((p ^ mK : ℕ) : M.K) * v :=
      M.logP_expP _ hdisk
    have hlog_rhs : M.logP (u ^ (p ^ mK)) = ((p ^ mK : ℕ) : M.K) * M.logP u :=
      logP_pow M u (p ^ mK) hu
    have hmul_eq : ((p ^ mK : ℕ) : M.K) * v = ((p ^ mK : ℕ) : M.K) * M.logP u := by
      rw [← hlog_lhs, hexp, hlog_rhs]
    exact p_pow_mul_inj M mK v (M.logP u) hmul_eq

/-! ### Top-Level Section 2 Theorem (Lemma 2.1) -/

/-- **Section 2 (`DiskInterdefinability`, Lemma 2.1(1)–(3) — Independent of `[OAI382]`).** -/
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
  exact ⟨expScale_margin, fun M => onePlusDisk_torsion_free M,
    fun M => fullDisk_interdefinability M, fun M => finiteExt_power_boost_and_logP M,
    fun M => onePlusDisk_pow_inj M⟩

end ExponentialAKE
