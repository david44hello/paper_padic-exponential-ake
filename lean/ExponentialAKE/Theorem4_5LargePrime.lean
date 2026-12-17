/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Target 5: Theorem 4(1)–(3) & Theorem 5(1) Large-Prime Transfer `(8.1)` (ZERO `[OAI382]`)

Proves **100% independently of `[OAI382]`** using genuine Mathlib `Computable`, `ComputablePred`,
and `Computable.find`:
1. **Theorem 4(1):** Constructs `extractRF : ℕ → ℕ × ℕ` via `Computable.find` over
   `Nat.unpair`-encoded `(Ψ_k, pf)` pairs, proving `Computable extractRF` and
   `isValidDeriv φ (extractRF φ).1 (extractRF φ).2 = true`;
2. **Theorem 4(2):** For any characteristic-`0` field `k` with `ComputablePred (asym.fieldRingHolds k)`,
   proves `ComputablePred (asym.laurentExpHolds k)` by composing with `transExpToPas` and `extractRF`;
3. **Theorem 4(3):** Proves `Th_asymp φ ↔ asym.allPseudofiniteModelsHolds φ` and
   `ComputablePred Th_asymp` by composing `transExpToPas`, `extractRF`, and `axFF.cofiniteFp_comp`;
4. **Theorem 5(1):** Constructs genuine `Computable` functions `transferQp, transferZp : ℕ → ℕ × ℕ`
   outputting `(Ψ_k, P(φ))` with `P(φ) = max 2 (max (derivMaxChar pf) (derivMaxTreeThreshold pf)) ≥ 2`
   and soundness on every prime `p > P(φ)`, PLUS `toLargePrimeTransferSpec` for Target 10 wiring!
-/

@[expose] public section

namespace ExponentialAKE

/-- Helper: composition of a `ComputablePred` with a `Computable` function is `ComputablePred`. -/
theorem computablePred_comp_asym {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  obtain ⟨d, hcomp⟩ := hp
  let _ : DecidablePred p := d
  let _ : DecidablePred (fun a => p (f a)) := fun a => d (f a)
  exact Computable.computablePred (hcomp.comp hf)

/-- **Theorem 4(1):** Genuine `Computable` extraction of `(Ψ_k, pf)` from `Σ_{exp-AKE}` via
`Computable.find` over `Nat.unpair`-encoded pairs. -/
theorem thm4_1_computable_rf_extraction (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF) :
    ∃ extractRF : ℕ → ℕ × ℕ,
      Computable extractRF ∧
      ∀ φ : ℕ, asym.isValidDeriv φ (extractRF φ).1 (extractRF φ).2 = true := by
  let P : ℕ → ℕ → Prop := fun φ code =>
    asym.isValidDeriv φ (Nat.unpair code).1 (Nat.unpair code).2 = true
  have hP_ex : ∀ φ : ℕ, ∃ code : ℕ, P φ code := by
    intro φ
    obtain ⟨Ψ, pf, h⟩ := asym.deriv_exists φ
    refine ⟨Nat.pair Ψ pf, ?_⟩
    simpa [P, Nat.unpair_pair] using h
  have hP_comp : ComputablePred (fun s : ℕ × ℕ => P s.1 s.2) := by
    refine Computable.computablePred (p := fun s : ℕ × ℕ => P s.1 s.2) ?_
    have hfun : Computable (fun s : ℕ × ℕ =>
        asym.isValidDeriv s.1 (Nat.unpair s.2).1 (Nat.unpair s.2).2) := by
      have hunp : Computable (fun s : ℕ × ℕ => Nat.unpair s.2) :=
        Primrec.unpair.to_comp.comp Computable.snd
      have harg : Computable (fun s : ℕ × ℕ =>
          (s.1, (Nat.unpair s.2).1, (Nat.unpair s.2).2)) :=
        Computable.pair Computable.fst (Computable.pair (Computable.fst.comp hunp) (Computable.snd.comp hunp))
      exact asym.isValidDeriv_comp.comp harg
    refine hfun.of_eq fun s => ?_
    simp [P]
  have hfind : Computable (fun φ : ℕ => Nat.find (hP_ex φ)) :=
    Computable.find hP_comp hP_ex
  let extractRF : ℕ → ℕ × ℕ := fun φ => Nat.unpair (Nat.find (hP_ex φ))
  refine ⟨extractRF, Primrec.unpair.to_comp.comp hfind, fun φ => Nat.find_spec (hP_ex φ)⟩

/-- Helper: `Computable` two-argument `max` on `ℕ`. -/
lemma computable_nat_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
  have hle : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
    Primrec.nat_le.computablePred.decide
  refine (Computable.cond hle Computable.snd Computable.fst).of_eq fun p => ?_
  by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.le_of_not_le]

/-- **Theorem 5(1) (Large-prime transfer `(8.1)` with explicit computable `P(φ) ≥ 2` — ZERO `[OAI382]`):**
Constructs genuine `Computable` functions `transferQp` and `transferZp` directly from Theorem 4(1)'s
derivation extractor and `derivMaxChar` / `derivMaxTreeThreshold`. -/
theorem thm5_1_explicit_prime_threshold (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF) :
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
  obtain ⟨extractRF, hextr_comp, hextr_spec⟩ := thm4_1_computable_rf_extraction axFF asym
  have hbound_comp : Computable (fun pf : ℕ =>
      max 2 (max (asym.derivMaxChar pf) (asym.derivMaxTreeThreshold pf))) :=
    computable_nat_max.comp (Computable.const 2)
      (computable_nat_max.comp asym.derivMaxChar_comp asym.derivMaxTreeThreshold_comp)
  let transferQp : ℕ → ℕ × ℕ := fun φ =>
    let res := extractRF (asym.transExpToPas φ)
    (res.1, max 2 (max (asym.derivMaxChar res.2) (asym.derivMaxTreeThreshold res.2)))
  let transferZp : ℕ → ℕ × ℕ := fun φ =>
    let res := extractRF (asym.transZpToPas φ)
    (res.1, max 2 (max (asym.derivMaxChar res.2) (asym.derivMaxTreeThreshold res.2)))
  have hQp_comp : Computable transferQp := by
    have hres : Computable (fun φ => extractRF (asym.transExpToPas φ)) :=
      hextr_comp.comp asym.transExpToPas_comp
    exact Computable.pair (Computable.fst.comp hres)
      (hbound_comp.comp (Computable.snd.comp hres))
  have hZp_comp : Computable transferZp := by
    have hres : Computable (fun φ => extractRF (asym.transZpToPas φ)) :=
      hextr_comp.comp asym.transZpToPas_comp
    exact Computable.pair (Computable.fst.comp hres)
      (hbound_comp.comp (Computable.snd.comp hres))
  refine ⟨⟨transferQp, hQp_comp, fun _ => le_max_left _ _, ?_⟩,
          ⟨transferZp, hZp_comp, fun _ => le_max_left _ _, ?_⟩⟩
  · intro φ p hp hlt
    exact asym.sound_qp φ _ _ p hp hlt (hextr_spec (asym.transExpToPas φ))
  · intro φ p hp hlt
    exact asym.sound_zp φ _ _ p hp hlt (hextr_spec (asym.transZpToPas φ))

/-- **Theorem 4(2):** Decidability of `Th(k((t)), +, ·, exp|_𝔪)` for every characteristic-`0`
field `k` with `ComputablePred (asym.fieldRingHolds k)` (ZERO `[OAI382]`). -/
theorem thm4_2_laurent_exp_decidable (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF) (k : asym.Char0Field)
    (hk : ComputablePred (asym.fieldRingHolds k)) :
    ComputablePred (asym.laurentExpHolds k) := by
  obtain ⟨extractRF, hextr_comp, hextr_spec⟩ := thm4_1_computable_rf_extraction axFF asym
  have hf : Computable (fun φ => (extractRF (asym.transExpToPas φ)).1) :=
    Computable.fst.comp (hextr_comp.comp asym.transExpToPas_comp)
  refine (computablePred_comp_asym hk hf).of_eq fun φ => ?_
  exact (asym.sound_laurent k φ _ _ (hextr_spec (asym.transExpToPas φ))).symm

/-- **Theorem 4(3):** Pseudofinite characterization and `ComputablePred` decidability of
`Th_asymp` (ZERO `[OAI382]`). -/
theorem thm4_3_asymptotic_theory_decidable (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF) :
    (∀ φ : ℕ,
      (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.qpExpHolds p φ) ↔
        asym.allPseudofiniteModelsHolds φ) ∧
    ComputablePred (fun φ : ℕ =>
      ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.qpExpHolds p φ) := by
  obtain ⟨extractRF, hextr_comp, hextr_spec⟩ := thm4_1_computable_rf_extraction axFF asym
  have hEquiv : ∀ φ : ℕ,
      (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.qpExpHolds p φ) ↔
      (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p →
        axFF.fpHolds p (extractRF (asym.transExpToPas φ)).1) := by
    intro φ
    set res := extractRF (asym.transExpToPas φ)
    set B := max 2 (max (asym.derivMaxChar res.2) (asym.derivMaxTreeThreshold res.2))
    have hsound : ∀ p, p.Prime → B < p → (asym.qpExpHolds p φ ↔ axFF.fpHolds p res.1) :=
      fun p hp hlt => asym.sound_qp φ res.1 res.2 p hp hlt (hextr_spec (asym.transExpToPas φ))
    constructor
    · rintro ⟨P0, hP0⟩
      refine ⟨max P0 B, fun p hp hlt => ?_⟩
      have h1 : P0 < p := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : B < p := lt_of_le_of_lt (le_max_right _ _) hlt
      exact (hsound p hp h2).mp (hP0 p hp h1)
    · rintro ⟨P0, hP0⟩
      refine ⟨max P0 B, fun p hp hlt => ?_⟩
      have h1 : P0 < p := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : B < p := lt_of_le_of_lt (le_max_right _ _) hlt
      exact (hsound p hp h2).mpr (hP0 p hp h1)
  refine ⟨fun φ => ?_, ?_⟩
  · rw [hEquiv φ, ← axFF.ax_thm8_pseudofinite,
      ← asym.sound_pseudofinite_models φ _ _ (hextr_spec (asym.transExpToPas φ))]
  · have hf : Computable (fun φ => (extractRF (asym.transExpToPas φ)).1) :=
      Computable.fst.comp (hextr_comp.comp asym.transExpToPas_comp)
    exact (computablePred_comp_asym axFF.cofiniteFp_comp hf).of_eq fun φ => (hEquiv φ).symm

/-- Packages Theorem 5(1) into a `LargePrimeTransferSpec axFF` for Target 10 wiring. -/
noncomputable def toLargePrimeTransferSpec (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF) : LargePrimeTransferSpec axFF :=
  let h51 := thm5_1_explicit_prime_threshold axFF asym
  { qpExpHolds := asym.qpExpHolds
    zpEpHolds := asym.zpEpHolds
    expNeg := asym.expNeg
    expNeg_comp := asym.expNeg_comp
    qpExpHolds_neg := asym.qpExpHolds_neg
    zpNeg := asym.zpNeg
    zpNeg_comp := asym.zpNeg_comp
    zpEpHolds_neg := asym.zpEpHolds_neg
    transferQp := h51.1.choose
    transferQp_comp := h51.1.choose_spec.1
    transferQp_ge := h51.1.choose_spec.2.1
    transferQp_iff := h51.1.choose_spec.2.2
    transferZp := h51.2.choose
    transferZp_comp := h51.2.choose_spec.1
    transferZp_ge := h51.2.choose_spec.2.1
    transferZp_iff := h51.2.choose_spec.2.2 }

/-- **Target 5 (`Theorem4_5LargePrime`, Thms 4(1)–(3) & 5(1) — ZERO `[OAI382]`):** -/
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
        (asym.zpEpHolds p φ ↔ axFF.fpHolds p (transferZp φ).1))) :=
  let h51 := thm5_1_explicit_prime_threshold axFF asym
  ⟨thm4_1_computable_rf_extraction axFF asym,
   thm4_2_laurent_exp_decidable axFF asym,
   thm4_3_asymptotic_theory_decidable axFF asym,
   h51.1, h51.2⟩

end ExponentialAKE
