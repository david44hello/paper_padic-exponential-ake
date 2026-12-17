/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Target 1: Uniform Gevrey Separated Power Series `𝒢_{m,n}` (Section 5, Unconditional)

Proves **100% unconditionally** (zero external interfaces, zero `[OAI382]`):
1. `expSeries ∈ 𝒢_{0,1}` with exact parameters `(B = 0, C = 1, S = ∅)` from Mathlib's Legendre
   formula `sub_one_mul_padicValNat_factorial`;
2. **Lemma 5.2(1)** (`lem52_gevrey_imp_weightedNorm`): Gevrey parameters `(B, C, S)` imply the
   weighted ultrametric norm bound `‖f‖_{p, η, K} ≤ p^{B (max_i η_i) / (p - 1)}` for every `p ∉ S`;
3. **Lemma 5.2(2)** (`lem52_weightedNorm_imp_gevrey`): conversely, a uniform weighted norm bound
   `‖f‖_{p, η, K} ≤ p^{M / (p - 1)}` for all primes `p ∉ S` implies `f ∈ 𝒢_{m,n}` (using Euclid's
   infinitude of primes to find primes `p ∉ S` with `v_p(c_{μ,ν}) = 0`);
4. **Lemma 5.3** (`lem53_uniform_padic_convergence`): for every prime `p > gevreyPrimeThreshold C S`,
   all `ν = 0` coefficients are `p`-integral and all `|ν| ≥ 1` terms satisfy
   `v_p(c_{μ,ν}) + |ν| ≥ |ν| · (1 - C / (p - 1)) > 0`.
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators

/-- For every prime `p` and every `k : ℕ`, `-(k : ℝ) / (p - 1) ≤ padicValRat p (1 / k!)`.
Derived directly from Legendre's identity `(p - 1) * v_p(k!) = k - s_p(k) ≤ k`. -/
theorem padicValRat_inv_factorial_ge (p k : ℕ) (hp : p.Prime) :
    -((k : ℝ)) / ((p : ℝ) - 1) ≤ (padicValRat p ((1 : ℚ) / (k.factorial : ℚ)) : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hval : padicValRat p ((1 : ℚ) / (k.factorial : ℚ)) = -(padicValNat p k.factorial : ℤ) := by
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  rw [hval, Int.cast_neg, Int.cast_natCast]
  have hleg : (p - 1) * padicValNat p k.factorial ≤ k := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have hlegR : ((p : ℝ) - 1) * (padicValNat p k.factorial : ℝ) ≤ (k : ℝ) := by
    have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (le_of_lt hp.one_lt), Nat.cast_one]
    rw [← h1]
    exact_mod_cast hleg
  rw [div_le_iff₀ hpm1_pos]
  linarith

/-- **Definition 5.1 example:** `exp(ρ_1) = ∑ ρ_1^k / k! ∈ 𝒢_{0,1}` with `(B = 0, C = 1, S = ∅)`. -/
theorem expSeries_isUniformGevrey : IsUniformGevrey expSeries 0 1 ∅ := by
  refine ⟨le_rfl, zero_le_one, ?_, ?_⟩
  · intro μ ν _
    simp [multiDeg]
  · intro p hp _ μ ν _
    have hdeg : multiDeg ν = ν 0 := by simp [multiDeg]
    rw [hdeg, one_mul]
    exact padicValRat_inv_factorial_ge p (ν 0) hp

/-- Equivalence between `weightedTermNorm p η K μ ν c ≤ p^{M/(p-1)}` and `-M ≤ weightedTermVal`
for a prime `p` and nonzero `c : ℚ`. -/
lemma weightedTermNorm_le_iff {m n : ℕ} {p : ℕ} (hp : p.Prime)
    (η : Fin m → ℝ) (K : Fin n → ℝ) (μ : Fin m → ℕ) (ν : Fin n → ℕ)
    {c : ℚ} (hc : c ≠ 0) (M : ℝ) :
    weightedTermNorm p η K μ ν c ≤ (p : ℝ) ^ (M / ((p : ℝ) - 1)) ↔
      -M ≤ weightedTermVal p η K μ ν c := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  simp only [weightedTermNorm, hc, ↓reduceIte]
  rw [Real.rpow_le_rpow_left_iff hp1]
  rw [div_le_div_iff_of_pos_right hpm1_pos]
  constructor <;> intro h <;> linarith

/-- **Lemma 5.2(1):** Every `f ∈ 𝒢_{m,n}` with parameters `(B, C, S)` satisfies the weighted
ultrametric norm bound `WeightedNormLe f p η K (B * ηMax)` for every prime `p ∉ S` whenever
`∀ i, η i ≤ ηMax` and `∀ j, C + B * ηMax ≤ K j`. -/
theorem lem52_gevrey_imp_weightedNorm {m n : ℕ} (f : FormalMixedSeries m n)
    (B C : ℝ) (S : Finset ℕ) (η : Fin m → ℝ) (K : Fin n → ℝ) (ηMax : ℝ)
    (hf : IsUniformGevrey f B C S)
    (_hη : ∀ i, 0 < η i) (_hK : ∀ j, 0 < K j)
    (hηMax0 : 0 ≤ ηMax) (hηMax : ∀ i, η i ≤ ηMax) (hKge : ∀ j, C + B * ηMax ≤ K j)
    (p : ℕ) (hp : p.Prime) (hpS : p ∉ S) :
    WeightedNormLe f p η K (B * ηMax) := by
  rcases hf with ⟨hB, _hC, hdeg, hval⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  intro μ ν hc
  rw [weightedTermNorm_le_iff hp η K μ ν hc (B * ηMax)]
  unfold weightedTermVal
  have hv1 : -(C * (multiDeg ν : ℝ)) ≤ ((p : ℝ) - 1) * (padicValRat p (f.coeff μ ν) : ℝ) := by
    have hv := hval p hp hpS μ ν hc
    have hmul := (div_le_iff₀ hpm1_pos).mp hv
    linarith
  have hηsum : (∑ i : Fin m, η i * (μ i : ℝ)) ≤ ηMax * (multiDeg μ : ℝ) := by
    calc (∑ i : Fin m, η i * (μ i : ℝ))
        ≤ ∑ i : Fin m, ηMax * (μ i : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hηMax i) (Nat.cast_nonneg _)
      _ = ηMax * (∑ i : Fin m, (μ i : ℝ)) := by rw [← Finset.mul_sum]
      _ = ηMax * (multiDeg μ : ℝ) := by simp [multiDeg]
  have hKsum : (C + B * ηMax) * (multiDeg ν : ℝ) ≤ ∑ j : Fin n, K j * (ν j : ℝ) := by
    calc (C + B * ηMax) * (multiDeg ν : ℝ)
        = ∑ j : Fin n, (C + B * ηMax) * (ν j : ℝ) := by
          simp [multiDeg, Finset.mul_sum]
      _ ≤ ∑ j : Fin n, K j * (ν j : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (hKge j) (Nat.cast_nonneg _)
  have hdeg_b : ηMax * (multiDeg μ : ℝ) ≤ ηMax * (B * (1 + (multiDeg ν : ℝ))) :=
    mul_le_mul_of_nonneg_left (hdeg μ ν hc) hηMax0
  linarith

/-- For any nonzero rational `c : ℚ` and any finite set `S : Finset ℕ`, there exists a prime
`p ∉ S` with `padicValRat p c = 0` (by Euclid's infinitude of primes). -/
lemma exists_prime_not_mem_padicValRat_eq_zero (S : Finset ℕ) {c : ℚ} (hc : c ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ padicValRat p c = 0 := by
  let N : ℕ := max (S.sup id) (max c.num.natAbs c.den) + 1
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, hp, ?_, ?_⟩
  · intro hpS
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) hpS
    omega
  · have hnum_pos : 0 < c.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)
    have hden_pos : 0 < c.den := c.den_pos
    have hnum_lt : c.num.natAbs < p := by omega
    have hden_lt : c.den < p := by omega
    have hndiv_num : ¬ (p ∣ c.num.natAbs) := fun hd =>
      Nat.not_lt.mpr (Nat.le_of_dvd hnum_pos hd) hnum_lt
    have hndiv_den : ¬ (p ∣ c.den) := fun hd =>
      Nat.not_lt.mpr (Nat.le_of_dvd hden_pos hd) hden_lt
    rw [padicValRat_def]
    have h1 : padicValInt p c.num = 0 := by
      rw [padicValInt, padicValNat.eq_zero_of_not_dvd hndiv_num]
    have h2 : padicValNat p c.den = 0 := padicValNat.eq_zero_of_not_dvd hndiv_den
    simp [h1, h2]

/-- **Lemma 5.2(2):** If `f ∈ FormalMixedSeries m n` satisfies `WeightedNormLe f p η K M`
for all primes `p ∉ S` (with `η_i > 0`, `K_j > 0`, `M ≥ 0`), then `f ∈ 𝒢_{m,n}`. -/
theorem lem52_weightedNorm_imp_gevrey {m n : ℕ} (f : FormalMixedSeries m n)
    (S : Finset ℕ) (η : Fin m → ℝ) (K : Fin n → ℝ) (M : ℝ)
    (hη : ∀ i, 0 < η i) (hK : ∀ j, 0 < K j) (hM : 0 ≤ M)
    (hnorm : ∀ p, p.Prime → p ∉ S → WeightedNormLe f p η K M) :
    InGevreyRing f := by
  let Kmax : ℝ := if hn : n = 0 then 0 else
    Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ K
  have hKmax_nonneg : 0 ≤ Kmax := by
    dsimp [Kmax]
    split_ifs with hn
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le (hK ⟨0, Nat.pos_of_ne_zero hn⟩)
        (Finset.le_sup' K (Finset.mem_univ _)))
  have hK_le : ∀ j : Fin n, K j ≤ Kmax := by
    intro j
    dsimp [Kmax]
    split_ifs with hn
    · exact absurd hn (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2))
    · exact Finset.le_sup' K (Finset.mem_univ j)
  let ηmin : ℝ := if hm : m = 0 then 1 else
    Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ η
  have hηmin_pos : 0 < ηmin := by
    dsimp [ηmin]
    split_ifs with hm
    · exact zero_lt_one
    · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf'
        (s := (Finset.univ : Finset (Fin m))) ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ η
      rw [hi0]
      exact hη i0
  have hηmin_le : ∀ i : Fin m, ηmin ≤ η i := by
    intro i
    dsimp [ηmin]
    split_ifs with hm
    · exact absurd hm (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
    · exact Finset.inf'_le η (Finset.mem_univ i)
  -- Prime denominators occurring in the finite polynomial P_0(ξ)
  let supp0 : Finset (Fin m → ℕ) := (f.finite_xi (fun _ => 0)).toFinset
  let S0 : Finset ℕ := supp0.biUnion fun μ => (f.coeff μ (fun _ => 0)).den.primeFactors
  let S' : Finset ℕ := S ∪ S0
  let B' : ℝ := if m = 0 then 0 else max (M / ηmin) (Kmax / ηmin)
  let C' : ℝ := Kmax + M
  refine ⟨B', C', S', ?_, ?_, ?_, ?_⟩
  · dsimp [B']
    split_ifs
    · exact le_rfl
    · exact le_trans (div_nonneg hM (le_of_lt hηmin_pos)) (le_max_left _ _)
  · dsimp [C']; linarith
  · -- Linear ξ-degree bound via a prime p ∉ S with v_p(c_{μ,ν}) = 0
    intro μ ν hc
    by_cases hm : m = 0
    · subst hm
      simp [multiDeg, B']
    · obtain ⟨p, hp, hpS, hvp0⟩ := exists_prime_not_mem_padicValRat_eq_zero S hc
      have hv := (weightedTermNorm_le_iff hp η K μ ν hc M).mp (hnorm p hp hpS μ ν hc)
      unfold weightedTermVal at hv
      rw [hvp0] at hv
      simp only [Int.cast_zero, mul_zero, zero_sub] at hv
      have hηlow : ηmin * (multiDeg μ : ℝ) ≤ ∑ i : Fin m, η i * (μ i : ℝ) := by
        calc ηmin * (multiDeg μ : ℝ)
            = ∑ i : Fin m, ηmin * (μ i : ℝ) := by simp [multiDeg, Finset.mul_sum]
          _ ≤ ∑ i : Fin m, η i * (μ i : ℝ) := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hηmin_le i) (Nat.cast_nonneg _)
      have hKupp : (∑ j : Fin n, K j * (ν j : ℝ)) ≤ Kmax * (multiDeg ν : ℝ) := by
        calc (∑ j : Fin n, K j * (ν j : ℝ))
            ≤ ∑ j : Fin n, Kmax * (ν j : ℝ) := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hK_le j) (Nat.cast_nonneg _)
          _ = Kmax * (multiDeg ν : ℝ) := by simp [multiDeg, Finset.mul_sum]
      have hlin : ηmin * (multiDeg μ : ℝ) ≤ M + Kmax * (multiDeg ν : ℝ) := by linarith
      have hB' : B' = max (M / ηmin) (Kmax / ηmin) := by simp [B', hm]
      rw [hB']
      have h1 : (multiDeg μ : ℝ) ≤ M / ηmin + (Kmax / ηmin) * (multiDeg ν : ℝ) := by
        have hrew : (M + Kmax * (multiDeg ν : ℝ)) / ηmin =
            M / ηmin + (Kmax / ηmin) * (multiDeg ν : ℝ) := by ring
        rw [← hrew, le_div_iff₀ hηmin_pos]
        linarith
      have hMle : M / ηmin ≤ max (M / ηmin) (Kmax / ηmin) := le_max_left _ _
      have hKle : Kmax / ηmin ≤ max (M / ηmin) (Kmax / ηmin) := le_max_right _ _
      have hν0 : (0 : ℝ) ≤ (multiDeg ν : ℝ) := Nat.cast_nonneg _
      nlinarith
  · -- Uniform Gevrey valuation bound for p ∉ S'
    intro p hp hpS' μ ν hc
    have hpS : p ∉ S := fun h => hpS' (Finset.mem_union_left S0 h)
    have hpS0 : p ∉ S0 := fun h => hpS' (Finset.mem_union_right S h)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    by_cases hν0 : multiDeg ν = 0
    · -- ν = 0: P_0(ξ) has no prime denominators outside S0
      have hνeq : ν = fun _ => 0 := by
        funext j
        have hj : ν j ≤ multiDeg ν := Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      subst hνeq
      have hμmem : μ ∈ supp0 := by
        simp [supp0, hc]
      have hpndiv : ¬ (p ∣ (f.coeff μ (fun _ => 0)).den) := by
        intro hd
        apply hpS0
        refine Finset.mem_biUnion.mpr ⟨μ, hμmem, ?_⟩
        exact Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt (f.coeff μ (fun _ => 0)).den_pos⟩
      rw [hν0]
      simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div]
      rw [padicValRat_def]
      have hden0 : padicValNat p (f.coeff μ (fun _ => 0)).den = 0 :=
        padicValNat.eq_zero_of_not_dvd hpndiv
      rw [hden0]
      simp only [Nat.cast_zero, sub_zero]
      exact_mod_cast (show (0 : ℤ) ≤ padicValInt p (f.coeff μ (fun _ => 0)).num from
        Int.natCast_nonneg _)
    · -- |ν| ≥ 1
      have hνge1 : (1 : ℝ) ≤ (multiDeg ν : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hν0
      have hv := (weightedTermNorm_le_iff hp η K μ ν hc M).mp (hnorm p hp hpS μ ν hc)
      unfold weightedTermVal at hv
      have hη_nonneg : 0 ≤ ∑ i : Fin m, η i * (μ i : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hη i)) (Nat.cast_nonneg _)
      have hKupp : (∑ j : Fin n, K j * (ν j : ℝ)) ≤ Kmax * (multiDeg ν : ℝ) := by
        calc (∑ j : Fin n, K j * (ν j : ℝ))
            ≤ ∑ j : Fin n, Kmax * (ν j : ℝ) := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hK_le j) (Nat.cast_nonneg _)
          _ = Kmax * (multiDeg ν : ℝ) := by simp [multiDeg, Finset.mul_sum]
      rw [div_le_iff₀ hpm1_pos]
      dsimp [C']
      nlinarith

/-- **Lemma 5.3:** Uniform `p`-adic convergence on `ℤ_p^m × (pℤ_p)^n` for every prime
`p > gevreyPrimeThreshold C S`. -/
theorem lem53_uniform_padic_convergence {m n : ℕ} (f : FormalMixedSeries m n)
    (B C : ℝ) (S : Finset ℕ) (hf : IsUniformGevrey f B C S)
    (p : ℕ) (hp : p.Prime) (hpP : gevreyPrimeThreshold C S < p) :
    (∀ μ ν, f.coeff μ ν ≠ 0 → multiDeg ν = 0 → 0 ≤ padicValRat p (f.coeff μ ν)) ∧
    (0 < 1 - C / ((p : ℝ) - 1) ∧
      ∀ μ ν, f.coeff μ ν ≠ 0 → 1 ≤ multiDeg ν →
        (multiDeg ν : ℝ) * (1 - C / ((p : ℝ) - 1)) ≤
          (padicValRat p (f.coeff μ ν) : ℝ) + (multiDeg ν : ℝ)) := by
  rcases hf with ⟨_hB, hC, _hdeg, hval⟩
  have hpS : p ∉ S := by
    intro h
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) h
    have hlt : S.sup id < p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hpP
    omega
  have hp_gt_C : C < (p : ℝ) - 1 := by
    have hfl : Nat.floor C + 1 < p :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hpP
    have hflR : (Nat.floor C : ℝ) + 1 ≤ (p : ℝ) - 1 := by
      have : Nat.floor C + 2 ≤ p := by omega
      have hcast : ((Nat.floor C + 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hlt : C < (Nat.floor C : ℝ) + 1 := Nat.lt_floor_add_one C
    linarith
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν hc hν0
    have hv := hval p hp hpS μ ν hc
    rw [hν0] at hv
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div] at hv
    exact_mod_cast hv
  · rw [sub_pos, div_lt_one hpm1_pos]
    exact hp_gt_C
  · intro μ ν hc _
    have hv := hval p hp hpS μ ν hc
    have hrew : (multiDeg ν : ℝ) * (1 - C / ((p : ℝ) - 1)) =
        -(C * (multiDeg ν : ℝ)) / ((p : ℝ) - 1) + (multiDeg ν : ℝ) := by ring
    rw [hrew]
    linarith

/-- **Target 1 (`GevreySystem`, Def. 5.1, Lemmas 5.2–5.3 — 100% Unconditional):** -/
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
              (padicValRat p (f.coeff μ ν) : ℝ) + (multiDeg ν : ℝ))) :=
  ⟨expSeries_isUniformGevrey,
   fun f B C S η K ηMax hf hη hK hηMax0 hηMax hKge p hp hpS =>
     lem52_gevrey_imp_weightedNorm f B C S η K ηMax hf hη hK hηMax0 hηMax hKge p hp hpS,
   fun f S η K M hη hK hM hnorm =>
     lem52_weightedNorm_imp_gevrey f S η K M hη hK hM hnorm,
   fun f B C S hf p hp hpP =>
     lem53_uniform_padic_convergence f B C S hf p hp hpP⟩

end ExponentialAKE
