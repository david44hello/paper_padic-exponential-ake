/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Section 2: Two-Polynomial Krasner Tower, Adjugate Desingularization, and Nakayama Certificate

This module proves the Section 2 results (Lemmas 2.2 and 2.4(1)–(2)) of
*One Algorithm Decides p-Adic Exponential Fields Across All Primes*, independent of `[OAI382]`:
1. **Lemma 2.2:** Projects the uniformity, degree-inequality (`1 ≤ d_n ≤ D_n`), and
   `GL_{D_n}(ℤ)` action-matrix assumptions from a supplied `KrasnerTowerData` interface;
2. **Lemma 2.4(1) (Unconditional Cramer/Adjugate Identity & Desingularization Deduction):**
   - Unconditional matrix identity `J.det * v k - ∑ i, ∑ s, (J.adjugate i s * v s) * J k i = 0`
     in any commutative ring `A`, ensuring the tangential differential operator `D_t` annihilates
     all `Q_1, ..., Q_r` identically;
   - Deduces a full `N × N` nonsingular Jacobian tuple at an isolated zero from the maximal-rank
     tuple and rank-`< N` graph-contradiction inputs of `IsolatedZeroAnalyticData`;
3. **Lemma 2.4(2) (Unconditional Commutative Algebra — Localized Nakayama Certificate):**
   In any Noetherian commutative ring `A` with prime ideal `I`, starting from the localized
   spanning hypothesis `I_I ≤ (Q_1, ..., Q_N)_I ⊔ I_I^2` in `Localization.AtPrime I`, Nakayama's
   lemma (`Submodule.le_of_le_smul_of_le_jacobson_bot`) yields for any finite tuple
   `P_1, ..., P_q ∈ I` a single common denominator `R ∈ A \ I` and elements `B_{ℓ,j} ∈ A` with
   `R * P_ℓ = ∑_{j=1}^N B_{ℓ,j} * Q_j` in `A`.
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators Matrix

/-! ### Part 1: Two-Polynomial Krasner Tower (Lemma 2.2) -/

theorem krasnerTower_spec (tower : KrasnerTowerData) :
    Computable₂ tower.polyQCode ∧ Computable₂ tower.polyHCode ∧
    Computable₂ tower.localDeg ∧ Computable₂ tower.globalDeg ∧
    ∀ p n, p.Prime → 1 ≤ n →
      1 ≤ tower.localDeg p n ∧ tower.localDeg p n ≤ tower.globalDeg p n ∧
      ∀ σ : Fin (tower.galoisOrder p n), IsUnit (tower.actionMat p n σ).det := by
  refine ⟨tower.polyQCode_comp, tower.polyHCode_comp, tower.localDeg_comp, tower.globalDeg_comp, ?_⟩
  intro p n hp hn
  exact ⟨tower.localDeg_pos p n hp hn, tower.local_le_global p n hp hn,
    fun σ => tower.actionMat_det_unit p n σ hp hn⟩

/-! ### Part 2a: Unconditional Cramer/Adjugate Tangential Annihilation Identity -/

theorem adjugate_tangential_annihilates {A : Type} [CommRing A] {r : ℕ}
    (J : Matrix (Fin r) (Fin r) A) (v : Fin r → A) (k : Fin r) :
    J.det * v k - ∑ i : Fin r, ∑ s : Fin r, (J.adjugate i s * v s) * J k i = 0 := by
  have hsum :
      (∑ i : Fin r, ∑ s : Fin r, (J.adjugate i s * v s) * J k i) = J.det * v k := by
    rw [Finset.sum_comm]
    have hinner :
        ∀ s : Fin r,
          (∑ i : Fin r, (J.adjugate i s * v s) * J k i) =
            (J * J.adjugate) k s * v s := by
      intro s
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [hinner, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  rw [hsum, sub_self]

/-! ### Part 2b: Full-Rank Isolated-Point Desingularization (Lemma 2.4(1)) -/

theorem isolated_zero_full_rank_jacobian {R : Type} [CommRing R] {N : ℕ}
    (D : IsolatedZeroAnalyticData R N) :
    let _ := D.ringA
    ∃ (qs : Fin N → D.A),
      (∀ i, D.evalAt (qs i) = 0) ∧
      IsUnit (D.evalAt (Matrix.det (fun i j : Fin N => D.deriv j (qs i)))) := by
  let _ := D.ringA
  rcases D.exists_max_rank_tuple with ⟨r, hr, qs, hzero, hunit, htang⟩
  have hnotlt : ¬ r < N := by
    intro hlt
    exact D.graph_contradiction_of_rank_lt r hlt ⟨qs, hzero, hunit, htang⟩
  have hrN : r = N := by omega
  subst hrN
  refine ⟨qs, hzero, ?_⟩
  simpa using hunit

/-! ### Part 3: Unconditional Nakayama Prime-Ideal Certificate (Lemma 2.4(2)) -/

theorem nakayama_prime_ideal_certificate
    {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [I.IsPrime]
    {N q : ℕ} (Q : Fin N → A) (P : Fin q → A)
    (_hQ : ∀ j, Q j ∈ I) (hP : ∀ ℓ, P ℓ ∈ I)
    (hgen : Ideal.map (algebraMap A (Localization.AtPrime I)) I ≤
      Ideal.span (Set.range (fun j => algebraMap A (Localization.AtPrime I) (Q j))) ⊔
      (Ideal.map (algebraMap A (Localization.AtPrime I)) I) ^ 2) :
    ∃ (R : A) (B : Fin q → Fin N → A),
      R ∉ I ∧ ∀ ℓ : Fin q, R * P ℓ = ∑ j : Fin N, B ℓ j * Q j := by
  let Loc := Localization.AtPrime I
  let f : A →+* Loc := algebraMap A Loc
  let m : Ideal Loc := Ideal.map f I
  let J : Ideal Loc := Ideal.span (Set.range (fun j : Fin N => f (Q j)))
  have hm_fg : m.FG := by
    classical
    rcases IsNoetherian.noetherian I with ⟨S, hS⟩
    refine ⟨S.image f, ?_⟩
    change Ideal.span (S : Set A) = I at hS
    rw [Finset.coe_image, ← Ideal.map_span, hS]
  have hm_eq_max : m = IsLocalRing.maximalIdeal Loc := Localization.AtPrime.map_eq_maximalIdeal
  have hm_le_jac : m ≤ Ideal.jacobson (⊥ : Ideal Loc) := by
    rw [hm_eq_max, IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal Loc) bot_ne_top]
  have hgen' : m ≤ J ⊔ m • m := by
    simpa only [m, J, f, smul_eq_mul, pow_two] using hgen
  have hm_le_J : m ≤ J :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hm_fg hm_le_jac hgen'
  -- Step 1: Write each f (P ℓ) as a Loc-linear combination ∑ j, c ℓ j * f (Q j).
  have hex_c : ∀ ℓ : Fin q, ∃ c : Fin N → Loc, f (P ℓ) = ∑ j : Fin N, c j * f (Q j) := by
    intro ℓ
    have hmem : f (P ℓ) ∈ J := hm_le_J (Ideal.mem_map_of_mem f (hP ℓ))
    rcases Ideal.mem_span_range_iff_exists_fun.1 hmem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa [smul_eq_mul] using hc.symm
  choose c hc using hex_c
  -- Step 2: Represent each c ℓ j as a fraction a ℓ j / s ℓ j with s ℓ j ∈ I.primeCompl.
  have hex_frac : ∀ (ℓ : Fin q) (j : Fin N),
      ∃ (a : A) (s : I.primeCompl), f (s : A) * c ℓ j = f a := by
    intro ℓ j
    rcases IsLocalization.surj I.primeCompl (c ℓ j) with ⟨⟨a, s⟩, hs⟩
    exact ⟨a, s, by simpa [mul_comm, f] using hs⟩
  choose a s has using hex_frac
  -- Step 3: Clear all fraction denominators simultaneously via a single s0 ∈ I.primeCompl.
  let s0 : I.primeCompl := ∏ x : Fin q × Fin N, s x.1 x.2
  let a' : Fin q → Fin N → A := fun ℓ j =>
    a ℓ j * ∏ x ∈ Finset.univ.erase (ℓ, j), ((s x.1 x.2 : I.primeCompl) : A)
  have hs0_mul : ∀ (ℓ : Fin q) (j : Fin N), f (s0 : A) * c ℓ j = f (a' ℓ j) := by
    intro ℓ j
    have hs0_eq :
        (s0 : A) = ((s ℓ j : I.primeCompl) : A) *
          ∏ x ∈ Finset.univ.erase (ℓ, j), ((s x.1 x.2 : I.primeCompl) : A) := by
      have hsub : (s0 : A) = ∏ x : Fin q × Fin N, ((s x.1 x.2 : I.primeCompl) : A) := by
        simp [s0]
      rw [hsub, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ℓ, j))]
    calc
      f (s0 : A) * c ℓ j
          = (f ((s ℓ j : I.primeCompl) : A) *
              f (∏ x ∈ Finset.univ.erase (ℓ, j), ((s x.1 x.2 : I.primeCompl) : A))) * c ℓ j := by
            rw [hs0_eq, map_mul]
      _ = (f ((s ℓ j : I.primeCompl) : A) * c ℓ j) *
            f (∏ x ∈ Finset.univ.erase (ℓ, j), ((s x.1 x.2 : I.primeCompl) : A)) := by
            ring
      _ = f (a ℓ j) *
            f (∏ x ∈ Finset.univ.erase (ℓ, j), ((s x.1 x.2 : I.primeCompl) : A)) := by
            rw [has ℓ j]
      _ = f (a' ℓ j) := by
            rw [← map_mul]
  -- Step 4: For each ℓ, f ((s0 : A) * P ℓ) = f (∑ j, a' ℓ j * Q j), so lift to A via t ℓ ∈ I.primeCompl.
  have hex_t : ∀ ℓ : Fin q,
      ∃ t : I.primeCompl, (t : A) * ((s0 : A) * P ℓ) = (t : A) * (∑ j : Fin N, a' ℓ j * Q j) := by
    intro ℓ
    have hloc : f ((s0 : A) * P ℓ) = f (∑ j : Fin N, a' ℓ j * Q j) := by
      rw [map_mul, hc ℓ, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← hs0_mul ℓ j, mul_assoc]
    exact (IsLocalization.eq_iff_exists I.primeCompl Loc).1 hloc
  choose t ht using hex_t
  -- Step 5: Combine all t ℓ into a single common denominator R = (∏ ℓ, t ℓ) * s0 ∉ I!
  let tAll : I.primeCompl := ∏ ℓ : Fin q, t ℓ
  let Rsub : I.primeCompl := tAll * s0
  refine ⟨(Rsub : A),
    fun ℓ j => (∏ ℓ' ∈ Finset.univ.erase ℓ, ((t ℓ' : I.primeCompl) : A)) * ((t ℓ : A) * a' ℓ j),
    Rsub.2, ?_⟩
  intro ℓ
  have htAll_eq :
      (tAll : A) = (∏ ℓ' ∈ Finset.univ.erase ℓ, ((t ℓ' : I.primeCompl) : A)) * (t ℓ : A) := by
    have hsub : (tAll : A) = ∏ ℓ' : Fin q, ((t ℓ' : I.primeCompl) : A) := by
      simp [tAll]
    rw [hsub, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), mul_comm]
  calc
    (Rsub : A) * P ℓ
        = (tAll : A) * ((s0 : A) * P ℓ) := by
          simp [Rsub, mul_assoc]
    _ = (∏ ℓ' ∈ Finset.univ.erase ℓ, ((t ℓ' : I.primeCompl) : A)) *
          ((t ℓ : A) * ((s0 : A) * P ℓ)) := by
          rw [htAll_eq, mul_assoc]
    _ = (∏ ℓ' ∈ Finset.univ.erase ℓ, ((t ℓ' : I.primeCompl) : A)) *
          ((t ℓ : A) * (∑ j : Fin N, a' ℓ j * Q j)) := by
          rw [ht ℓ]
    _ = ∑ j : Fin N,
          ((∏ ℓ' ∈ Finset.univ.erase ℓ, ((t ℓ' : I.primeCompl) : A)) * ((t ℓ : A) * a' ℓ j)) *
            Q j := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring

/-! ### Top-Level Section 2 Theorem (Lemmas 2.2 & 2.4) -/

/-- **Section 2 (`LocalAlgebraAdjugate`, Lemmas 2.2 & 2.4(1)–(2) — Independent of `[OAI382]`).** -/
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
  refine ⟨krasnerTower_spec tower, ?_, ?_, ?_⟩
  · intro A _ r J v k
    exact adjugate_tangential_annihilates J v k
  · intro R _ N D
    exact isolated_zero_full_rank_jacobian D
  · intro A _ _ I _ N q Q P hQ hP hgen
    exact nakayama_prime_ideal_certificate I Q P hQ hP hgen

end ExponentialAKE
