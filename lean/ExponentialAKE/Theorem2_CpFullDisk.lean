/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core
public import ExponentialAKE.Theorem1_LocalPadic

/-!
# Section 4: `ℂ_p` Full-Disk and Closed-Subdisk Decidability Reductions (Theorem 2)

This module proves the genuine Mathlib computability and formula-level effective
model-completeness reductions for Theorem 2 of
*One Algorithm Decides p-Adic Exponential Fields Across All Primes* on the supplied interfaces
`KrasnerTowerData`, `PadicSchanuelInterface`, `LocalPadicDecisionSystem`, and `CpFullDiskSystem`:
1. Routes the positive-level `𝒪_{K_n, exp}` (`1 ≤ n`) decision procedure through Theorem 1
   (`zpec_joint_computable` from `Theorem1_LocalPadic`), combined with the supplied `[Mar13]`
   effective model-completeness and algebraic-extension reduction inputs and Post's theorem, to
   prove `ComputablePred cp.ocpExpHolds`;
2. Theorem 2(1): Applies the supplied computable sentence and formula bi-interpretations to deduce
   `ComputablePred cp.cpOpenDiskHolds` and formula-level (free-variable `env`) computable effective
   model-completeness on strict `𝒟_p` (excluding full `log_p|_{1 + 𝔪_{ℂ_p}}` decidability);
3. Theorem 2(2): Deduces `ComputablePred (cp.cpClosedSubdiskHolds γ hγ)` and formula-level
   computable effective model-completeness for every `γ > 1 / (p - 1)` (inclusive `≥`).
-/

@[expose] public section

namespace ExponentialAKE

/-! ### Step 1: Decidability of `𝒪_{p,exp}` Routed Through Theorem 1 (Positive Levels `1 ≤ n`) -/

theorem ocpExp_computable
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel)
    {p : ℕ} (cp : CpFullDiskSystem tower schanuel loc p) :
    ComputablePred cp.ocpExpHolds := by
  -- Uniform-in-level decidability of 𝒪_{K_{k+1}, exp} routed through Theorem 1
  have hzpec : ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.zpecHolds s.1 s.2) :=
    zpec_joint_computable tower schanuel loc
  have hsucc_snd : Computable (fun q : ℕ × ℕ => q.2 + 1) :=
    Primrec.succ.to_comp.comp Computable.snd
  have hokn_map : Computable (fun q : ℕ × ℕ => (p, cp.interpOknToZpec (q.2 + 1) q.1)) :=
    (Computable.const p).pair (cp.interpOknToZpec_comp.comp hsucc_snd Computable.fst)
  have hokn_pred : ComputablePred (fun q : ℕ × ℕ => cp.oknExpHolds (q.2 + 1) q.1) := by
    refine (computablePred_comp hzpec hokn_map).of_eq fun q => ?_
    constructor
    · rintro ⟨_, h⟩
      exact (cp.interpOknToZpec_iff (q.2 + 1) q.1 (Nat.succ_pos q.2)).2 h
    · intro h
      exact ⟨cp.hp, (cp.interpOknToZpec_iff (q.2 + 1) q.1 (Nat.succ_pos q.2)).1 h⟩
  rcases ComputablePred.computable_iff.1 hokn_pred with ⟨oknB, hoknB, hoknEq⟩
  have hokn_iff : ∀ ψ k : ℕ, oknB (ψ, k) = true ↔ cp.oknExpHolds (k + 1) ψ := fun ψ k => by
    have := congrFun hoknEq (ψ, k)
    simpa using this.symm
  have hex_pos_iff : ∀ ψ : ℕ,
      (∃ k : ℕ, cp.oknExpHolds (k + 1) ψ) ↔ (∃ n : ℕ, 1 ≤ n ∧ cp.oknExpHolds n ψ) := by
    intro ψ
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, Nat.succ_pos k, hk⟩
    · rintro ⟨n, hn, hok⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact ⟨k, hok⟩
  -- Positive REPred via [Mar13, Thm 6.3.6 & Prop. 6.4.1]
  have hRE_pos : REPred cp.ocpExpHolds := by
    have hposB : Computable (fun q : ℕ × ℕ => oknB (cp.ocpToEx q.1, q.2)) :=
      hoknB.comp ((cp.ocpToEx_comp.comp Computable.fst).pair Computable.snd)
    refine (rePred_exists_bool (b := fun φ k => oknB (cp.ocpToEx φ, k)) hposB).of_eq fun φ => ?_
    simp only [hokn_iff, hex_pos_iff]
    rw [cp.ocpToEx_iff φ, cp.mar13_prop641 (cp.ocpToEx φ) (cp.ocpToEx_isEx φ)]
  -- Complement REPred via negation + [Mar13, Thm 6.3.6 & Prop. 6.4.1]
  have hRE_neg : REPred (fun φ => ¬ cp.ocpExpHolds φ) := by
    have hnegB : Computable (fun q : ℕ × ℕ => oknB (cp.ocpToEx (cp.ocpNeg q.1), q.2)) :=
      hoknB.comp ((cp.ocpToEx_comp.comp (cp.ocpNeg_comp.comp Computable.fst)).pair Computable.snd)
    refine (rePred_exists_bool (b := fun φ k => oknB (cp.ocpToEx (cp.ocpNeg φ), k)) hnegB).of_eq
      fun φ => ?_
    simp only [hokn_iff, hex_pos_iff]
    rw [← cp.mar13_prop641 (cp.ocpToEx (cp.ocpNeg φ)) (cp.ocpToEx_isEx (cp.ocpNeg φ)),
      ← cp.ocpToEx_iff (cp.ocpNeg φ), cp.ocpHolds_neg φ]
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨hRE_pos, hRE_neg⟩

/-! ### Top-Level Section 4 Theorem (Theorem 2) -/

/-- **Section 4 (`Theorem2_CpFullDisk`, Theorem 2 — Uses `[OAI382]` via Theorem 1).** -/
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
  have hocp : ComputablePred cp.ocpExpHolds := ocpExp_computable tower schanuel loc cp
  refine ⟨hocp, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact (computablePred_comp hocp cp.transOpenToOcp_comp).of_eq fun φ =>
        (cp.transOpenToOcp_iff φ).symm
    · refine ⟨fun φ => cp.transOcpExFormulaToOpenEx (cp.ocpFormulaToEx (cp.transOpenFormulaToOcp φ)),
        cp.transOcpExFormulaToOpenEx_comp.comp
          (cp.ocpFormulaToEx_comp.comp cp.transOpenFormulaToOcp_comp), ?_⟩
      intro φ env
      have hisEx : cp.isOcpExFormula (cp.ocpFormulaToEx (cp.transOpenFormulaToOcp φ)) :=
        cp.ocpFormulaToEx_isEx _
      refine ⟨cp.transOcpExFormulaToOpenEx_isEx _ hisEx, ?_⟩
      rw [cp.transOpenFormulaToOcp_iff φ env,
        cp.ocpFormulaToEx_iff (cp.transOpenFormulaToOcp φ) (cp.liftEnvOpen env),
        ← cp.transOcpExFormulaToOpenEx_iff _ env hisEx]
  · intro γ hγ
    refine ⟨?_, ?_⟩
    · exact (computablePred_comp hocp (cp.transClosedToOcp_comp γ hγ)).of_eq fun φ =>
        (cp.transClosedToOcp_iff γ hγ φ).symm
    · refine ⟨fun φ =>
          cp.transOcpExFormulaToClosedEx γ hγ (cp.ocpFormulaToEx (cp.transClosedFormulaToOcp γ hγ φ)),
        (cp.transOcpExFormulaToClosedEx_comp γ hγ).comp
          (cp.ocpFormulaToEx_comp.comp (cp.transClosedFormulaToOcp_comp γ hγ)), ?_⟩
      intro φ env
      have hisEx : cp.isOcpExFormula (cp.ocpFormulaToEx (cp.transClosedFormulaToOcp γ hγ φ)) :=
        cp.ocpFormulaToEx_isEx _
      refine ⟨cp.transOcpExFormulaToClosedEx_isEx γ hγ _ hisEx, ?_⟩
      rw [cp.transClosedFormulaToOcp_iff γ hγ φ env,
        cp.ocpFormulaToEx_iff (cp.transClosedFormulaToOcp γ hγ φ) (cp.liftEnvClosed γ hγ env),
        ← cp.transOcpExFormulaToClosedEx_iff γ hγ _ env hisEx]

end ExponentialAKE
