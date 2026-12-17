/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core
public import ExponentialAKE.Theorem1_LocalPadic

/-!
# Sample Joint `Nonempty` Consistency Witnesses for Abstract Interfaces in `Core.lean`

Mechanically certifies inside Lean 4 (standard axioms only, zero placeholders) sample inhabitance of
every abstract interface structure and every **joint** hypothesis tuple across all 10 declarations
in `Challenge.lean` (these are sample consistency witnesses ruling out vacuity/contradiction, not
constructions of the intended `p`-adic/analytic models):
1. `FormalSeriesAlgebraInterface 0 0` inhabited by actual rational multiplication and division;
2. Joint Target 3 tuple `(CL17SeparatedExtensionInterface, DiffAxSchanuelInterface, WExpZeroTestSystem)`;
3. Joint Target 4 tuple `(ExpLanguageCoding, DenefPasAKEInterface lang, UltraproductTransferData lang ake Unit)`
   with nonempty admissible model family `Unit` and nonempty ultrafilter index `Unit`;
4. Sample Target 6 & 7 witnesses (`ValuedExpDiskModel 3`, `FiniteExtExpLogModel 3 1`, and
   `IsolatedZeroAnalyticData ℚ 0`);
5. Joint Target 5, 7, 8, 9, 10 tuple `(AxFiniteFieldInterface, AsymptoticExpAKESystem,
   KrasnerTowerData, PadicSchanuelInterface, LocalPadicDecisionSystem, CpFullDiskSystem,
   hQpAgree, hZpAgree)`.
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators

/-- **1. `FormalSeriesAlgebraInterface 0 0` is genuinely inhabited by actual rational multiplication
and exact rational division** (verifying zero contradiction with existential `M1`). -/
theorem formalSeriesAlgebra_zero_nonempty : Nonempty (FormalSeriesAlgebraInterface 0 0) := by
  classical
  let z0 : Fin 0 → ℕ := Fin.elim0
  let mul0 : FormalMixedSeries 0 0 → FormalMixedSeries 0 0 → FormalMixedSeries 0 0 :=
    fun f g =>
      { coeff := fun _ _ => f.coeff z0 z0 * g.coeff z0 z0
        finite_xi := fun _ => Set.toFinite _ }
  refine ⟨⟨mul0, ?_, ?_⟩⟩
  · intro f g B1 C1 B2 C2 S1 S2 hf hg
    refine ⟨add_nonneg hf.1 hg.1, le_trans hf.2.1 (le_max_left _ _), ?_, ?_⟩
    · intro μ ν _
      have : multiDeg μ = 0 := by simp [multiDeg]
      rw [this, Nat.cast_zero]
      have h1 : (0 : ℝ) ≤ 1 + (multiDeg ν : ℝ) := by positivity
      exact mul_nonneg (add_nonneg hf.1 hg.1) h1
    · intro p hp hpS μ ν hc
      have hν0 : multiDeg ν = 0 := by simp [multiDeg]
      rw [hν0]
      simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div]
      have hne : f.coeff z0 z0 * g.coeff z0 z0 ≠ 0 := hc
      have hfne : f.coeff z0 z0 ≠ 0 := left_ne_zero_of_mul hne
      have hgne : g.coeff z0 z0 ≠ 0 := right_ne_zero_of_mul hne
      have hpS1 : p ∉ S1 := fun h => hpS (Finset.mem_union_left _ h)
      have hpS2 : p ∉ S2 := fun h => hpS (Finset.mem_union_right _ h)
      have hv1 := hf.2.2.2 p hp hpS1 z0 z0 hfne
      have hv2 := hg.2.2.2 p hp hpS2 z0 z0 hgne
      have hmz : multiDeg z0 = 0 := by simp [multiDeg]
      rw [hmz] at hv1 hv2
      simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div] at hv1 hv2
      have : Fact p.Prime := ⟨hp⟩
      change (0 : ℝ) ≤ (padicValRat p (f.coeff z0 z0 * g.coeff z0 z0) : ℝ)
      rw [padicValRat.mul hfne hgne, Int.cast_add]
      linarith
  · intro r g fs inits η' K' S M0 δ _ _ hM0 _ hinits hunit hgNorm _
    by_cases hr : r = 0
    · subst hr
      refine ⟨Fin.elim0, g, 0, le_rfl, fun μ ν => ?_, fun i => Fin.elim0 i,
        fun _ _ _ i => Fin.elim0 i, hgNorm, fun _ _ _ i => Fin.elim0 i⟩
      simp
    · have hr0 : 0 < r := Nat.pos_of_ne_zero hr
      let i0 : Fin r := ⟨0, hr0⟩
      let c0 : ℚ := (fs i0).coeff z0 z0
      have hinit0 : inits i0 = (z0, z0) := by
        ext a <;> exact Fin.elim0 a
      have hc0_ne : c0 ≠ 0 := by
        have h := (hinits i0).1
        rwa [hinit0] at h
      let h0 : FormalMixedSeries 0 0 :=
        { coeff := fun _ _ => g.coeff z0 z0 / c0
          finite_xi := fun _ => Set.toFinite _ }
      let hs : Fin r → FormalMixedSeries 0 0 := fun i =>
        if i = i0 then h0 else seriesZero 0 0
      refine ⟨hs, seriesZero 0 0, M0, hM0, ?_, ?_, ?_, ?_, ?_⟩
      · intro μ ν
        have hμ : μ = z0 := funext fun a => Fin.elim0 a
        have hν : ν = z0 := funext fun a => Fin.elim0 a
        subst hμ hν
        rw [Finset.sum_eq_single i0]
        · simp only [hs, ↓reduceIte, mul0, h0, seriesZero, add_zero]
          exact (div_mul_cancel₀ _ hc0_ne).symm
        · intro i _ hne
          simp [hs, hne, mul0, seriesZero]
        · intro hnot; exact (hnot (Finset.mem_univ i0)).elim
      · intro i μ ν hc
        by_cases hi : i = i0
        · subst hi
          refine ⟨⟨fun a => Fin.elim0 a, fun b => Fin.elim0 b⟩, fun j hj => ?_⟩
          exact absurd hj (not_lt_of_ge (Nat.zero_le j.1))
        · simp [hs, hi, seriesZero] at hc
      · intro _ _ hc; simp [seriesZero] at hc
      · intro _ _ _ _ _ hc; simp [seriesZero] at hc
      · intro p hp hpS i μ ν hc
        by_cases hi : i = i0
        · subst hi
          have hμ : μ = z0 := funext fun a => Fin.elim0 a
          have hν : ν = z0 := funext fun a => Fin.elim0 a
          subst hμ hν
          have hgne : g.coeff z0 z0 ≠ 0 := by
            intro h0g
            simp [hs, h0, h0g] at hc
          have hvp_c0 : padicValRat p c0 = 0 := by
            have h := hunit p hp hpS i0
            rwa [hinit0] at h
          have : Fact p.Prime := ⟨hp⟩
          have hvp_eq : padicValRat p ((hs i0).coeff z0 z0) = padicValRat p (g.coeff z0 z0) := by
            change padicValRat p (g.coeff z0 z0 / c0) = _
            rw [padicValRat.div hgne hc0_ne, hvp_c0, sub_zero]
          have hnorm_eq : weightedTermNorm p η' K' z0 z0 ((hs i0).coeff z0 z0) =
              weightedTermNorm p η' K' z0 z0 (g.coeff z0 z0) := by
            simp only [weightedTermNorm, hc, hgne, ↓reduceIte, weightedTermVal, hvp_eq]
          rw [hnorm_eq]
          exact hgNorm p hp hpS z0 z0 hgne
        · simp [hs, hi, seriesZero] at hc

/-- **2. Joint `Nonempty` consistency witness for Target 3 (`cl17`, `axDiff`, `zsys`).** -/
theorem target3_consistency_witness :
    ∃ (_ : CL17SeparatedExtensionInterface)
      (axDiff : DiffAxSchanuelInterface),
      Nonempty (WExpZeroTestSystem axDiff) := by
  let cl17 : CL17SeparatedExtensionInterface :=
    { StrictModel := Unit
      SeparatedModel := Unit
      isHenselianStrict := fun _ => True
      isCoordInjCompatStrict := fun _ => True
      isHenselianSep := fun _ => True
      isCoordInjCompatSep := fun _ => True
      IsExtension := fun _ _ => True
      expand := fun _ => ()
      expand_spec := fun _ _ _ => ⟨trivial, trivial, trivial⟩
      expand_unique := fun _ _ _ _ _ => rfl }
  let axDiff : DiffAxSchanuelInterface :=
    { L := ℚ
      ringL := inferInstance
      qLinIndepModConst := fun _ => True
      isDiffExpPair := fun _ _ => True
      trdegOverC := fun {k} _ _ => k + 1
      trdegOverCt := fun {k} _ _ => k
      trdeg_t_drop := fun _ _ => le_rfl
      ax_diff_schanuel := fun _ _ _ _ _ _ => le_rfl }
  let zsys : WExpZeroTestSystem axDiff :=
    { isZeroTree := fun _ => True
      truncNonzero := fun _ _ => false
      truncNonzero_comp := (Computable.const false).to₂
      truncNonzero_iff := fun _ => by simp
      henselCert := fun _ _ => true
      henselCert_comp := (Computable.const true).to₂
      henselCert_sound := fun _ _ _ => trivial
      henselCert_complete := fun _ _ _ => ⟨0, rfl⟩ }
  exact ⟨cl17, axDiff, ⟨zsys⟩⟩

/-- **3. Joint `Nonempty` consistency witness for Target 4 (`lang`, `ake`, `ultra`) with
nonempty model family `Unit` and nonempty ultrafilter index `Unit`.** -/
theorem target4_consistency_witness :
    ∃ (lang : ExpLanguageCoding) (ake : DenefPasAKEInterface lang),
      Nonempty ake.Model ∧ Nonempty (UltraproductTransferData lang ake Unit) := by
  let lang : ExpLanguageCoding :=
    { embedExpToG := id
      interpRF := id
      interpVG := id }
  let M : EquicharZeroGStructure lang :=
    { VF := Unit
      RF := Unit
      VG := Unit
      satG := fun n => Even n
      satExp := fun n => Even n
      satRF := fun n => Even n
      satVG := fun n => Even n
      satExp_iff_satG := fun _ => Iff.rfl
      satRF_iff_satG := fun _ => Iff.rfl
      satVG_iff_satG := fun _ => Iff.rfl
      inValRing := fun _ => True
      inMaxIdeal := fun _ => True
      evalG := fun _ _ _ _ _ => ()
      permSeries := fun _ _ f => f
      perm_covariant := fun _ _ _ _ _ _ _ => rfl
      embedSeries := fun _ _ _ => seriesZero _ _
      coord_inj_compat := fun _ _ _ _ _ _ _ => rfl }
  let ake : DenefPasAKEInterface lang :=
    { Model := Unit
      struct := fun _ => M
      PasModel := Unit
      toG := fun _ => M
      qeTranslate := fun φ => PureRFVGBool.rfAtom φ
      qe_sound := fun _ _ => Iff.rfl
      satLift := fun _ => ()
      satLift_elem_G := fun _ _ => Iff.rfl
      satLift_elem_RF := fun _ _ => Iff.rfl
      satLift_elem_VG := fun _ _ => Iff.rfl }
  let ultra : UltraproductTransferData lang ake Unit :=
    { ultraQp := fun _ => ()
      laurentFu := fun _ => ()
      rf_equiv := fun _ _ => Iff.rfl
      vg_equiv := fun _ _ => Iff.rfl
      satLE_ultraQp := fun _ n => Even n
      satLE_laurentFu := fun _ n => Even n
      negLE := fun n => n + 1
      satLE_ultraQp_neg := fun _ n => by simp [Nat.even_add_one]
      satLE_laurentFu_neg := fun _ n => by simp [Nat.even_add_one]
      univUnif := id
      laurent_unif_aut := fun _ _ h => h
      ultraQp_unif_inst := fun _ _ h => h }
  exact ⟨lang, ake, ⟨()⟩, ⟨ultra⟩⟩

/-- **4. Sample consistency witnesses for Target 6 (`ValuedExpDiskModel 3`, `FiniteExtExpLogModel 3 1`)
and Target 7 (`IsolatedZeroAnalyticData ℚ 0`).** -/
theorem targets6_7_sample_consistency_witness :
    Nonempty (ValuedExpDiskModel 3) ∧
    Nonempty (FiniteExtExpLogModel 3 1) ∧
    Nonempty (IsolatedZeroAnalyticData ℚ 0) := by
  let vm : ValuedExpDiskModel 3 :=
    { hp := Nat.prime_three
      K := PUnit
      ringK := inferInstance
      val := fun _ => 0
      inDisk := fun _ => True
      inDisk_spec := fun z => ⟨fun _ => Or.inl (Subsingleton.elim z 0), fun _ => trivial⟩
      inDisk_zero := trivial
      inDisk_add := fun _ _ _ _ => trivial
      inDisk_nsmul := fun _ _ _ => trivial
      inRing := fun _ => True
      inMaxIdeal := fun _ => True
      disk_subset_maxIdeal := fun _ _ => trivial
      maxIdeal_subset_ring := fun _ _ => trivial
      scale_maps_ring_to_disk := fun _ _ => trivial
      pow_scale_maps_ring_to_disk := fun _ _ _ => trivial
      val_pow_scale_ge := fun _ x _ => Or.inl (Subsingleton.elim _ 0)
      inOnePlusDisk := fun _ => True
      inOnePlusDisk_iff := fun _ => Iff.rfl
      onePlusDisk_mul := fun _ _ _ _ => trivial
      onePlusDisk_inv := fun _ _ => ⟨PUnit.unit, trivial, Subsingleton.elim _ _⟩
      p_power_root_val_le := fun ζ _ _ hne _ => (hne (Subsingleton.elim ζ 1)).elim
      coprime_root_trivial := fun ζ _ _ _ _ _ => Subsingleton.elim ζ 1
      expP := fun _ => PUnit.unit
      Ep := fun _ => PUnit.unit
      expP_maps_disk := fun _ _ => trivial
      expP_add := fun _ _ _ _ => Subsingleton.elim _ _
      expP_zero := Subsingleton.elim _ _
      expP_outside := fun _ h => (h trivial).elim
      Ep_def := fun _ _ => Subsingleton.elim _ _
      expP_inj := fun x y _ _ _ => Subsingleton.elim x y }
  let fm : FiniteExtExpLogModel 3 1 :=
    { toValuedExpDiskModel := vm
      he := le_rfl
      inOnePlusMax := fun _ => True
      inOnePlusMax_iff := fun _ => Iff.rfl
      onePlusMax_mul := fun _ _ _ _ => trivial
      maxIdeal_val_ge := fun y _ hne => (hne (Subsingleton.elim y 0)).elim
      pow_p_val_step := fun _ _ => Or.inl (Subsingleton.elim _ 0)
      pow_p_preserves_max := fun _ _ => trivial
      logP := fun _ => PUnit.unit
      logP_mul := fun _ _ _ _ => Subsingleton.elim _ _
      logP_one := Subsingleton.elim _ _
      logP_expP := fun _ _ => Subsingleton.elim _ _
      expP_logP := fun _ _ => Subsingleton.elim _ _
      p_mul_inj := fun x y _ => Subsingleton.elim x y }
  let iz : IsolatedZeroAnalyticData ℚ 0 :=
    { A := ℚ
      ringA := inferInstance
      deriv := fun i => Fin.elim0 i
      evalAt := id
      evalAt_zero := rfl
      evalAt_add := fun _ _ => rfl
      evalAt_mul := fun _ _ => rfl
      graph_contradiction_of_rank_lt := fun _ hr => (Nat.not_lt_zero _ hr).elim
      exists_max_rank_tuple :=
        ⟨0, le_rfl, Fin.elim0, fun i => Fin.elim0 i, by
          dsimp only [id]
          convert (isUnit_one : IsUnit (1 : ℚ))
          exact Matrix.det_isEmpty (A := (fun i _ : Fin 0 => (Fin.elim0 i : ℚ) : Matrix (Fin 0) (Fin 0) ℚ)),
          fun _ t => Fin.elim0 t⟩ }
  exact ⟨⟨vm⟩, ⟨fm⟩, ⟨iz⟩⟩

/-- **5. Sample joint `Nonempty` consistency witness for Targets 5, 7, 8, 9, and 10 together**
(including `AxFiniteFieldInterface`, `AsymptoticExpAKESystem`, `KrasnerTowerData`,
`PadicSchanuelInterface`, `LocalPadicDecisionSystem`, `CpFullDiskSystem`, AND both agreement
fields `hQpAgree` & `hZpAgree`). -/
theorem targets5_7_8_9_10_joint_consistency_witness :
    ∃ (axFF : AxFiniteFieldInterface)
      (asym : AsymptoticExpAKESystem axFF)
      (tower : KrasnerTowerData)
      (schanuel : PadicSchanuelInterface)
      (loc : LocalPadicDecisionSystem tower schanuel),
      Nonempty (CpFullDiskSystem tower schanuel loc 2) ∧
      (∀ p φ, p.Prime → (asym.qpExpHolds p φ ↔ loc.qpExpHolds p φ)) ∧
      (∀ p φ, p.Prime → (asym.zpEpHolds p φ ↔ loc.zpEpHolds p φ)) := by
  have hEven_comp : ComputablePred (fun n : ℕ => Even n) := by
    refine ComputablePred.computable_iff.mpr ⟨fun n => decide (n % 2 = 0), ?_, ?_⟩
    · have hmod : Computable (fun n : ℕ => n % 2) :=
        Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2)
      exact (Primrec.eq.computablePred.decide.comp (Computable.pair hmod (Computable.const 0)))
    · funext n
      exact propext (by simp [Nat.even_iff])
  have hEven_pair : ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ Even s.2) :=
    computablePred_and
      (computablePred_comp computablePred_prime Computable.fst)
      (computablePred_comp hEven_comp Computable.snd)
  have hCof_eq : ∀ Ψ : ℕ, (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → Even Ψ) ↔ Even Ψ := by
    intro Ψ
    constructor
    · rintro ⟨P0, h⟩
      obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (P0 + 1)
      exact h p hp (by omega)
    · intro h; exact ⟨0, fun _ _ _ => h⟩
  have hAll_eq : ∀ Ψ : ℕ, (∀ p : ℕ, p.Prime → Even Ψ) ↔ Even Ψ := fun Ψ =>
    ⟨fun h => h 2 Nat.prime_two, fun h _ _ => h⟩
  let axFF : AxFiniteFieldInterface :=
    { fpHolds := fun _ Ψ => Even Ψ
      fpHolds_comp := hEven_pair
      ringNeg := fun n => n + 1
      ringNeg_comp := Primrec.succ.to_comp
      fpHolds_neg := fun _ Ψ _ => by simp [Nat.even_add_one]
      cofiniteFp_comp := hEven_comp.of_eq fun Ψ => (hCof_eq Ψ).symm
      allFp_comp := hEven_comp.of_eq fun Ψ => (hAll_eq Ψ).symm
      disjSmallChar := fun Ψ _ => Ψ
      disjSmallChar_comp := Computable.fst
      allFp_disjSmallChar_iff := fun Ψ N => by
        rw [hAll_eq Ψ]
        constructor
        · intro h _ _ _; exact h
        · intro h
          obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + 1)
          exact h p hp (by omega)
      allChar0Pseudofinite := fun Ψ => Even Ψ
      ax_thm8_pseudofinite := fun Ψ => (hCof_eq Ψ).symm }
  let asym : AsymptoticExpAKESystem axFF :=
    { qpExpHolds := fun _ φ => Even φ
      zpEpHolds := fun _ φ => Even φ
      expNeg := fun n => n + 1
      expNeg_comp := Primrec.succ.to_comp
      qpExpHolds_neg := fun _ φ _ => by simp [Nat.even_add_one]
      zpNeg := fun n => n + 1
      zpNeg_comp := Primrec.succ.to_comp
      zpEpHolds_neg := fun _ φ _ => by simp [Nat.even_add_one]
      transExpToPas := id
      transExpToPas_comp := Computable.id
      transZpToPas := id
      transZpToPas_comp := Computable.id
      isValidDeriv := fun φ Ψ _ => decide (φ = Ψ)
      isValidDeriv_comp :=
        Primrec.eq.computablePred.decide.comp
          (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))
      deriv_exists := fun φ => ⟨φ, 0, by simp⟩
      derivMaxChar := fun _ => 2
      derivMaxChar_comp := Computable.const 2
      derivMaxTreeThreshold := fun _ => 2
      derivMaxTreeThreshold_comp := Computable.const 2
      sound_qp := fun φ Ψ _ _ _ _ h => by
        have : φ = Ψ := by simpa using h
        subst this; exact Iff.rfl
      sound_zp := fun φ Ψ _ _ _ _ h => by
        have : φ = Ψ := by simpa using h
        subst this; exact Iff.rfl
      Char0Field := Unit
      fieldRingHolds := fun _ φ => Even φ
      laurentExpHolds := fun _ φ => Even φ
      sound_laurent := fun _ φ Ψ _ h => by
        have : φ = Ψ := by simpa using h
        subst this; exact Iff.rfl
      allPseudofiniteModelsHolds := fun φ => Even φ
      sound_pseudofinite_models := fun φ Ψ _ h => by
        have : φ = Ψ := by simpa using h
        subst this; exact Iff.rfl }
  let tower : KrasnerTowerData :=
    { polyQCode := fun _ _ => 0
      polyHCode := fun _ _ => 0
      polyQCode_comp := (Computable.const 0).to₂
      polyHCode_comp := (Computable.const 0).to₂
      localDeg := fun _ _ => 1
      globalDeg := fun _ _ => 1
      localDeg_comp := (Computable.const 1).to₂
      globalDeg_comp := (Computable.const 1).to₂
      localDeg_pos := fun _ _ _ _ => le_rfl
      local_le_global := fun _ _ _ _ => le_rfl
      galoisOrder := fun _ _ => 1
      galoisOrder_eq_localDeg := fun _ _ _ _ => rfl
      actionMat := fun _ _ _ => 1
      actionMat_det_unit := fun _ _ _ _ _ => by simp }
  let schanuel : PadicSchanuelInterface :=
    { Cp := fun _ => Unit
      zeroCp := fun _ => ()
      val := fun _ _ => 0
      expP := fun _ _ => ()
      qLinDim := fun _ => 0
      trdegExp := fun _ => 0
      padic_schanuel := fun _ _ _ _ _ => le_rfl }
  let loc : LocalPadicDecisionSystem tower schanuel :=
    { zpecHolds := fun _ φ => Even φ
      qpExpLogHolds := fun _ φ => Even φ
      qpExpHolds := fun _ φ => Even φ
      zpEpHolds := fun _ φ => Even φ
      zpecNeg := fun n => n + 1
      zpecNeg_comp := Primrec.succ.to_comp
      zpecHolds_neg := fun _ φ _ => by simp [Nat.even_add_one]
      toExistential := fun _ φ => φ
      toExistential_comp := Computable.snd
      isExistential := fun _ => True
      toExistential_isEx := fun _ _ _ => trivial
      toExistential_iff := fun _ _ _ => Iff.rfl
      exCertCheck := fun _ ψ _ => decide (ψ % 2 = 0)
      exCertCheck_comp :=
        Primrec.eq.computablePred.decide.comp
          (Computable.pair
            (Primrec.nat_mod.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 2))
            (Computable.const 0))
      exCertCheck_sound := fun _ ψ _ _ _ h => by
        have : ψ % 2 = 0 := by simpa using h
        exact Nat.even_iff.mpr this
      exCertCheck_complete := fun _ _ _ ψ _ _ h => ⟨0, by simp [Nat.even_iff.mp h]⟩
      interpQpExpLog := fun _ φ => φ
      interpQpExpLog_comp := Computable.snd
      interpQpExpLog_iff := fun _ _ _ => Iff.rfl
      interpQpExp := fun _ φ => φ
      interpQpExp_comp := Computable.snd
      interpQpExp_iff := fun _ _ _ => Iff.rfl
      interpZpEp := fun _ φ => φ
      interpZpEp_comp := Computable.snd
      interpZpEp_iff := fun _ _ _ => Iff.rfl
      FinExt := fun _ => Unit
      finExtExpLogHolds := fun _ φ => Even φ
      interpFinExt := fun _ φ => φ
      interpFinExt_comp := fun _ => Computable.id
      interpFinExt_iff := fun _ _ _ => Iff.rfl }
  let cp : CpFullDiskSystem tower schanuel loc 2 :=
    { hp := Nat.prime_two
      ocpExpHolds := fun φ => Even φ
      cpOpenDiskHolds := fun φ => Even φ
      cpClosedSubdiskHolds := fun _ _ φ => Even φ
      EnvOcp := Unit
      EnvCp := Unit
      ocpFormulaHolds := fun φ _ => Even φ
      cpOpenFormulaHolds := fun φ _ => Even φ
      cpClosedFormulaHolds := fun _ _ φ _ => Even φ
      oknExpHolds := fun _ ψ => Even ψ
      interpOknToZpec := fun _ ψ => ψ
      interpOknToZpec_comp := Computable.snd
      interpOknToZpec_iff := fun _ _ _ => Iff.rfl
      ocpNeg := fun n => n + 1
      ocpNeg_comp := Primrec.succ.to_comp
      ocpHolds_neg := fun φ => by simp [Nat.even_add_one]
      ocpToEx := id
      ocpToEx_comp := Computable.id
      isOcpEx := fun _ => True
      ocpToEx_isEx := fun _ => trivial
      ocpToEx_iff := fun _ => Iff.rfl
      ocpFormulaToEx := id
      ocpFormulaToEx_comp := Computable.id
      isOcpExFormula := fun _ => True
      ocpFormulaToEx_isEx := fun _ => trivial
      ocpFormulaToEx_iff := fun _ _ => Iff.rfl
      mar13_prop641 := fun ψ _ => ⟨fun h => ⟨1, le_rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
      transOpenToOcp := id
      transOpenToOcp_comp := Computable.id
      transOpenToOcp_iff := fun _ => Iff.rfl
      transOpenFormulaToOcp := id
      transOpenFormulaToOcp_comp := Computable.id
      transOcpExFormulaToOpenEx := id
      transOcpExFormulaToOpenEx_comp := Computable.id
      isCpOpenExFormula := fun _ => True
      transOcpExFormulaToOpenEx_isEx := fun _ _ => trivial
      liftEnvOpen := id
      transOpenFormulaToOcp_iff := fun _ _ => Iff.rfl
      transOcpExFormulaToOpenEx_iff := fun _ _ _ => Iff.rfl
      transClosedToOcp := fun _ _ => id
      transClosedToOcp_comp := fun _ _ => Computable.id
      transClosedToOcp_iff := fun _ _ _ => Iff.rfl
      transClosedFormulaToOcp := fun _ _ => id
      transClosedFormulaToOcp_comp := fun _ _ => Computable.id
      transOcpExFormulaToClosedEx := fun _ _ => id
      transOcpExFormulaToClosedEx_comp := fun _ _ => Computable.id
      isCpClosedExFormula := fun _ _ _ => True
      transOcpExFormulaToClosedEx_isEx := fun _ _ _ _ => trivial
      liftEnvClosed := fun _ _ => id
      transClosedFormulaToOcp_iff := fun _ _ _ _ => Iff.rfl
      transOcpExFormulaToClosedEx_iff := fun _ _ _ _ _ => Iff.rfl }
  exact ⟨axFF, asym, tower, schanuel, loc, ⟨cp⟩, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end ExponentialAKE
