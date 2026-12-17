/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Section 6: Pure Denef–Pas Sentence-Level QE Consequence & Canonical Exponential AKE (Thm 3)
**(Independent of `[OAI382]`)**

Derives Theorem 3(1) and Theorem 3(2) directly from the sentence-level consequence of Theorem 6.1
(finite Boolean combinations of pure `RF`-sentences and pure `VG`-sentences) + `ℵ_1`-saturated
cross-section lifting over the indexed admissible model family `ake.Model` — never assuming AKE:
1. Structural induction on `PureRFVGBool`: equal `RF`-theories and equal `VG`-theories imply equal
   evaluation of every finite Boolean combination of pure `RF`/`VG` sentences;
2. **Theorem 3(1):** For any two admissible models `K, L : ake.Model` (arbitrary value groups
   `Γ_K, Γ_L` and separate-block coordinate-injection-compatible separated `𝒢`-structures),
   `(K ≡_{ℒ_𝒢} L) ↔ (k_K ≡ k_L ∧ Γ_K ≡ Γ_L)`, and hence `k_K ≡ k_L ∧ Γ_K ≡ Γ_L → K ≡_{ℒ_exp} L`;
3. **Theorem 3(2):** For every `u : U`,
   - `ultraQp u` and `laurentFu u` are `ℒ_exp`-elementarily equivalent, AND
   - `satLE_ultraQp u θ ↔ satLE_laurentFu u θ` via the continuous uniformizer-automorphism `Φ_ϖ`
     and `∀ ϖ (v(ϖ) = 1 → θ(ϖ))` argument.
-/

@[expose] public section

namespace ExponentialAKE

/-- Structural induction on `PureRFVGBool`: elementarily equivalent residue fields and arbitrary
value groups evaluate every finite Boolean combination of pure `RF`/`VG` sentences identically. -/
theorem evalPureRFVGBool_congr (satRF1 satVG1 satRF2 satVG2 : ℕ → Prop)
    (hRF : ∀ ψ, satRF1 ψ ↔ satRF2 ψ) (hVG : ∀ χ, satVG1 χ ↔ satVG2 χ)
    (b : PureRFVGBool) :
    evalPureRFVGBool satRF1 satVG1 b ↔ evalPureRFVGBool satRF2 satVG2 b := by
  induction b with
  | rfAtom ψ => exact hRF ψ
  | vgAtom χ => exact hVG χ
  | neg b ih => exact not_congr ih
  | conj b1 b2 ih1 ih2 => exact and_congr ih1 ih2
  | disj b1 b2 ih1 ih2 => exact or_congr ih1 ih2

/-- **Theorem 3(1) (Canonical Exponential AKE for arbitrary value groups, derived from Thm 6.1):**
Lifts `K, L : ake.Model` to `ℵ_1`-saturated Denef–Pas models `ake.satLift K, ake.satLift L`
admitting angular components `ac` and applies `ake.qe_sound` + `evalPureRFVGBool_congr`. -/
theorem thm3_1_canonical_exponential_ake (lang : ExpLanguageCoding)
    (ake : DenefPasAKEInterface lang) (K L : ake.Model) :
    ((∀ φ, (ake.struct K).satG φ ↔ (ake.struct L).satG φ) ↔
      ((∀ ψ, (ake.struct K).satRF ψ ↔ (ake.struct L).satRF ψ) ∧
       (∀ χ, (ake.struct K).satVG χ ↔ (ake.struct L).satVG χ))) ∧
    (((∀ ψ, (ake.struct K).satRF ψ ↔ (ake.struct L).satRF ψ) ∧
      (∀ χ, (ake.struct K).satVG χ ↔ (ake.struct L).satVG χ)) →
      ∀ φ, (ake.struct K).satExp φ ↔ (ake.struct L).satExp φ) := by
  have hmain : (∀ φ, (ake.struct K).satG φ ↔ (ake.struct L).satG φ) ↔
      ((∀ ψ, (ake.struct K).satRF ψ ↔ (ake.struct L).satRF ψ) ∧
       (∀ χ, (ake.struct K).satVG χ ↔ (ake.struct L).satVG χ)) := by
    constructor
    · intro hG
      refine ⟨fun ψ => ?_, fun χ => ?_⟩
      · rw [(ake.struct K).satRF_iff_satG, (ake.struct L).satRF_iff_satG]
        exact hG (lang.interpRF ψ)
      · rw [(ake.struct K).satVG_iff_satG, (ake.struct L).satVG_iff_satG]
        exact hG (lang.interpVG χ)
    · rintro ⟨hRF, hVG⟩ φ
      let K' := ake.satLift K
      let L' := ake.satLift L
      have hRF' : ∀ ψ, (ake.toG K').satRF ψ ↔ (ake.toG L').satRF ψ := fun ψ =>
        (ake.satLift_elem_RF K ψ).trans ((hRF ψ).trans (ake.satLift_elem_RF L ψ).symm)
      have hVG' : ∀ χ, (ake.toG K').satVG χ ↔ (ake.toG L').satVG χ := fun χ =>
        (ake.satLift_elem_VG K χ).trans ((hVG χ).trans (ake.satLift_elem_VG L χ).symm)
      calc (ake.struct K).satG φ
          ↔ (ake.toG K').satG φ := (ake.satLift_elem_G K φ).symm
        _ ↔ evalPureRFVGBool (ake.toG K').satRF (ake.toG K').satVG (ake.qeTranslate φ) :=
            ake.qe_sound K' φ
        _ ↔ evalPureRFVGBool (ake.toG L').satRF (ake.toG L').satVG (ake.qeTranslate φ) :=
            evalPureRFVGBool_congr _ _ _ _ hRF' hVG' (ake.qeTranslate φ)
        _ ↔ (ake.toG L').satG φ := (ake.qe_sound L' φ).symm
        _ ↔ (ake.struct L).satG φ := ake.satLift_elem_G L φ
  refine ⟨hmain, ?_⟩
  intro hRV φ
  rw [(ake.struct K).satExp_iff_satG, (ake.struct L).satExp_iff_satG]
  exact hmain.mpr hRV (lang.embedExpToG φ)

/-- **Theorem 3(2) (Asymptotic `p`-adic ultraproduct transfer in `ℒ_exp` AND `ℒ_E`):**
Transfers `ℒ_exp` directly via Theorem 3(1) and then proves the uniformizer-scaled `ℒ_E`
equivalence via the continuous automorphism `Φ_ϖ` (`laurent_unif_aut`) and instantiation at
`ϖ = (p)/𝒰` (`ultraQp_unif_inst`), applied to both `θ` and `¬ θ`. -/
theorem thm3_2_ultraproduct_and_uniformizer_transfer (lang : ExpLanguageCoding)
    (ake : DenefPasAKEInterface lang) {U : Type}
    (ultra : UltraproductTransferData lang ake U) (u : U) :
    (∀ φ, (ake.struct (ultra.ultraQp u)).satExp φ ↔ (ake.struct (ultra.laurentFu u)).satExp φ) ∧
    (∀ θ, ultra.satLE_ultraQp u θ ↔ ultra.satLE_laurentFu u θ) := by
  have hExp : ∀ φ, (ake.struct (ultra.ultraQp u)).satExp φ ↔
      (ake.struct (ultra.laurentFu u)).satExp φ :=
    (thm3_1_canonical_exponential_ake lang ake (ultra.ultraQp u) (ultra.laurentFu u)).2
      ⟨ultra.rf_equiv u, ultra.vg_equiv u⟩
  have hImp : ∀ θ, ultra.satLE_laurentFu u θ → ultra.satLE_ultraQp u θ := fun θ hL =>
    ultra.ultraQp_unif_inst u θ ((hExp (ultra.univUnif θ)).mpr (ultra.laurent_unif_aut u θ hL))
  refine ⟨hExp, fun θ => ⟨?_, hImp θ⟩⟩
  intro hQ
  by_contra hNotL
  have hLneg : ultra.satLE_laurentFu u (ultra.negLE θ) :=
    (ultra.satLE_laurentFu_neg u θ).mpr hNotL
  have hQneg : ultra.satLE_ultraQp u (ultra.negLE θ) := hImp (ultra.negLE θ) hLneg
  exact ((ultra.satLE_ultraQp_neg u θ).mp hQneg) hQ

/-- **Section 6 (`Theorem3_ExponentialAKE`, Thm 6.1 consequence & Thm 3(1)–(2) — Independent of `[OAI382]`):** -/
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
      (∀ θ, ultra.satLE_ultraQp u θ ↔ ultra.satLE_laurentFu u θ)) :=
  ⟨evalPureRFVGBool_congr,
   thm3_1_canonical_exponential_ake lang ake,
   thm3_2_ultraproduct_and_uniformizer_transfer lang ake ultra⟩

end ExponentialAKE
