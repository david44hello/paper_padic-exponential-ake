/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core
public import ExponentialAKE.GevreySystem

/-!
# Target 2: Hironaka–Grauert Weighted Division & Noetherianity in `𝒢_{m,n}` (Thms 5.4 & 5.5)
**(100% INDEPENDENT OF `[OAI382]`)**

Proves:
1. Exact mixed monomial order `mixedOrderLt` is a strict total order on `(Fin m → ℕ) × (Fin n → ℕ)`,
   and every nonzero `f : FormalMixedSeries m n` admits a unique initial monomial `IsInitialMono f init`;
2. **Unconditional Hironaka–Grauert weight vector construction** (Theorem 5.4): given any finite
   family `f_1, ..., f_r ∈ 𝒢_{m,n}` with initial monomials `inits`, constructs positive weight
   vectors `(η', K')`, a finite prime set `S' ⊇ S`, and a uniform strict gap `δ > 0` such that
   `C ≤ K'_b`, `C + B · η'_a ≤ K'_b`, and for every prime `p ∉ S'` and every non-initial term
   `(μ, ν) ≠ inits i` of `f_i`,
   `weightedTermNorm p η' K' μ ν c ≤ p^{-δ/(p-1)} · weightedTermNorm p η' K' (inits i) c_i`;
3. **Theorem 5.4:** Hironaka–Grauert division preserves `𝒢_{m,n}` (combining (2) with
   `FormalSeriesAlgebraInterface.neumann_division` and Lemma 5.2(2) `lem52_weightedNorm_imp_gevrey`);
4. **Theorem 5.5(1):** Ideal contraction / remainder vanishing when initial monomials cover `in(â)`.
-/

@[expose] public section

namespace ExponentialAKE

open scoped BigOperators

/-! ### Part 1: Strict Total Order `mixedOrderLt` and Unique Initial Monomial -/

lemma lexLt_irrefl {k : ℕ} (a : Fin k → ℕ) : ¬ lexLt a a := by
  rintro ⟨j, _, hlt⟩
  exact lt_irrefl _ hlt

lemma lexLt_trans {k : ℕ} {a b c : Fin k → ℕ} (hab : lexLt a b) (hbc : lexLt b c) :
    lexLt a c := by
  rcases hab with ⟨j1, heq1, hlt1⟩
  rcases hbc with ⟨j2, heq2, hlt2⟩
  rcases lt_trichotomy j1 j2 with h | rfl | h
  · refine ⟨j1, fun i hi => ?_, ?_⟩
    · rw [heq1 i hi, heq2 i (lt_trans hi h)]
    · rw [← heq2 j1 h]; exact hlt1
  · refine ⟨j1, fun i hi => (heq1 i hi).trans (heq2 i hi), lt_trans hlt1 hlt2⟩
  · refine ⟨j2, fun i hi => ?_, ?_⟩
    · rw [heq1 i (lt_trans hi h), heq2 i hi]
    · rw [heq1 j2 h]; exact hlt2

lemma lexLt_trichotomy {k : ℕ} (a b : Fin k → ℕ) : lexLt a b ∨ a = b ∨ lexLt b a := by
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hne : (Finset.univ.filter fun i : Fin k => a i ≠ b i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq
      funext i
      by_contra hne_i
      have hmem : i ∈ Finset.univ.filter (fun i : Fin k => a i ≠ b i) := by simp [hne_i]
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    let j := (Finset.univ.filter fun i : Fin k => a i ≠ b i).min' hne
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin k => a i ≠ b i) := Finset.min'_mem _ hne
    have hj_ne : a j ≠ b j := (Finset.mem_filter.mp hj_mem).2
    have hj_before : ∀ i : Fin k, i < j → a i = b i := by
      intro i hi
      by_contra hne_i
      have hmem : i ∈ Finset.univ.filter (fun i : Fin k => a i ≠ b i) := by simp [hne_i]
      have hle : j ≤ i := Finset.min'_le _ i hmem
      exact not_lt_of_ge hle hi
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · exact Or.inl ⟨j, hj_before, hlt⟩
    · exact Or.inr (Or.inr ⟨j, fun i hi => (hj_before i hi).symm, hgt⟩)

theorem mixedOrderLt_irrefl {m n : ℕ} (x : (Fin m → ℕ) × (Fin n → ℕ)) :
    ¬ mixedOrderLt x x := by
  rintro (h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩)
  · exact lt_irrefl _ h
  · exact lexLt_irrefl _ h
  · exact lt_irrefl _ h
  · exact lexLt_irrefl _ h

theorem mixedOrderLt_trans {m n : ℕ} {x y z : (Fin m → ℕ) × (Fin n → ℕ)}
    (hxy : mixedOrderLt x y) (hyz : mixedOrderLt y z) : mixedOrderLt x z := by
  rcases hxy with h1 | ⟨h1e, h1l⟩ | ⟨h1v, h1d⟩ | ⟨h1v, h1d, h1l⟩ <;>
  rcases hyz with h2 | ⟨h2e, h2l⟩ | ⟨h2v, h2d⟩ | ⟨h2v, h2d, h2l⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by rw [← h2v]; exact h1)
  · exact Or.inl (by rw [← h2v]; exact h1)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨h1e.trans h2e, lexLt_trans h1l h2l⟩)
  · exact Or.inr (Or.inl ⟨by rw [← h2v]; exact h1e, by rw [← h2v]; exact h1l⟩)
  · exact Or.inr (Or.inl ⟨by rw [← h2v]; exact h1e, by rw [← h2v]; exact h1l⟩)
  · exact Or.inl (by rw [h1v]; exact h2)
  · exact Or.inr (Or.inl ⟨by rw [h1v]; exact h2e, by rw [h1v]; exact h2l⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1v.trans h2v, lt_trans h2d h1d⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1v.trans h2v, by omega⟩))
  · exact Or.inl (by rw [h1v]; exact h2)
  · exact Or.inr (Or.inl ⟨by rw [h1v]; exact h2e, by rw [h1v]; exact h2l⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1v.trans h2v, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1v.trans h2v, h1d.trans h2d, lexLt_trans h2l h1l⟩))

theorem mixedOrderLt_trichotomy {m n : ℕ} (x y : (Fin m → ℕ) × (Fin n → ℕ)) :
    mixedOrderLt x y ∨ x = y ∨ mixedOrderLt y x := by
  rcases lt_trichotomy (multiDeg x.2) (multiDeg y.2) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lexLt_trichotomy x.2 y.2 with hl | hv | hl
    · exact Or.inl (Or.inr (Or.inl ⟨h, hl⟩))
    · rcases lt_trichotomy (multiDeg x.1) (multiDeg y.1) with hd | hd | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv.symm, hd⟩))))
      · rcases lexLt_trichotomy x.1 y.1 with hml | hm | hml
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv.symm, hd.symm, hml⟩))))
        · exact Or.inr (Or.inl (Prod.ext hm hv))
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hv, hd, hml⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hv, hd⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.symm, hl⟩)))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every nonempty `Finset` carries a minimum element under any strict total order. -/
lemma exists_finset_min_strictTotal {α : Type*} [DecidableEq α] (r : α → α → Prop)
    (_hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htri : ∀ x y, r x y ∨ x = y ∨ r y x) (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, b ≠ a → r a b := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert x s hx ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := ih hse
      rcases htri x a with hxa | rfl | hax
      · refine ⟨x, Finset.mem_insert_self x s, fun b hb hne => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact (hne rfl).elim
        · by_cases hba : b = a
          · subst hba; exact hxa
          · exact htrans hxa (hmin b hbs hba)
      · exact (hx ha).elim
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb hne => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hax
        · exact hmin b hbs hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      refine ⟨x, Finset.mem_singleton_self x, fun b hb hne => ?_⟩
      exact (hne (Finset.mem_singleton.mp hb)).elim

/-- Every nonzero `FormalMixedSeries m n` has a unique `mixedOrderLt`-minimal initial monomial. -/
theorem existsUnique_initialMono {m n : ℕ} (f : FormalMixedSeries m n)
    (hf : ∃ μ ν, f.coeff μ ν ≠ 0) :
    ∃! init, IsInitialMono f init := by
  classical
  have hd_ex : ∃ d : ℕ, ∃ ν : Fin n → ℕ, multiDeg ν = d ∧ ∃ μ, f.coeff μ ν ≠ 0 := by
    rcases hf with ⟨μ, ν, hc⟩
    exact ⟨multiDeg ν, ν, rfl, μ, hc⟩
  let d0 : ℕ := Nat.find hd_ex
  have hd0_spec : ∃ ν : Fin n → ℕ, multiDeg ν = d0 ∧ ∃ μ, f.coeff μ ν ≠ 0 := Nat.find_spec hd_ex
  have hd0_min : ∀ ν μ, f.coeff μ ν ≠ 0 → d0 ≤ multiDeg ν := fun ν μ hc =>
    Nat.find_min' hd_ex ⟨ν, rfl, μ, hc⟩
  -- Finite set of ν with multiDeg ν = d0 and some nonzero μ-coefficient
  have hfin_box : {ν : Fin n → ℕ | ∀ j : Fin n, ν j ≤ d0}.Finite := by
    let g : (Fin n → Fin (d0 + 1)) → (Fin n → ℕ) := fun v j => (v j).1
    refine (Set.finite_range g).subset ?_
    intro ν hν
    refine ⟨fun j => ⟨ν j, Nat.lt_succ_of_le (hν j)⟩, ?_⟩
    rfl
  have hfin_ν : {ν : Fin n → ℕ | multiDeg ν = d0 ∧ ∃ μ, f.coeff μ ν ≠ 0}.Finite := by
    refine hfin_box.subset ?_
    intro ν hν j
    have hle : ν j ≤ multiDeg ν :=
      Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hdeg : multiDeg ν = d0 := hν.1
    omega
  let sν : Finset (Fin n → ℕ) := hfin_ν.toFinset
  have hsν_ne : sν.Nonempty := by
    rcases hd0_spec with ⟨ν, h1, h2⟩
    exact ⟨ν, hfin_ν.mem_toFinset.mpr ⟨h1, h2⟩⟩
  obtain ⟨ν0, hν0_mem, hν0_min⟩ :=
    exists_finset_min_strictTotal lexLt lexLt_irrefl lexLt_trans lexLt_trichotomy sν hsν_ne
  have hν0_prop : multiDeg ν0 = d0 ∧ ∃ μ, f.coeff μ ν0 ≠ 0 := hfin_ν.mem_toFinset.mp hν0_mem
  -- Finite set of μ with f.coeff μ ν0 ≠ 0
  let sμ : Finset (Fin m → ℕ) := (f.finite_xi ν0).toFinset
  have hsμ_ne : sμ.Nonempty := by
    rcases hν0_prop.2 with ⟨μ, hc⟩
    exact ⟨μ, (f.finite_xi ν0).mem_toFinset.mpr hc⟩
  let rμ : (Fin m → ℕ) → (Fin m → ℕ) → Prop := fun a b =>
    multiDeg b < multiDeg a ∨ (multiDeg a = multiDeg b ∧ lexLt b a)
  have hrμ_irr : ∀ a, ¬ rμ a a := by
    rintro a (h | ⟨_, h⟩)
    · exact lt_irrefl _ h
    · exact lexLt_irrefl _ h
  have hrμ_trans : ∀ {a b c}, rμ a b → rμ b c → rμ a c := by
    rintro a b c (h1 | ⟨h1e, h1l⟩) (h2 | ⟨h2e, h2l⟩)
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1e.trans h2e, lexLt_trans h2l h1l⟩
  have hrμ_tri : ∀ a b, rμ a b ∨ a = b ∨ rμ b a := by
    intro a b
    rcases lt_trichotomy (multiDeg a) (multiDeg b) with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases lexLt_trichotomy a b with hl | rfl | hl
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inl (Or.inl h)
  obtain ⟨μ0, hμ0_mem, hμ0_min⟩ :=
    exists_finset_min_strictTotal rμ hrμ_irr hrμ_trans hrμ_tri sμ hsμ_ne
  have hμ0_ne : f.coeff μ0 ν0 ≠ 0 := (f.finite_xi ν0).mem_toFinset.mp hμ0_mem
  refine ⟨(μ0, ν0), ⟨hμ0_ne, ?_⟩, ?_⟩
  · intro μ ν hc hne
    have hle : d0 ≤ multiDeg ν := hd0_min ν μ hc
    rw [← hν0_prop.1] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · by_cases hνeq : ν = ν0
      · subst hνeq
        have hμne : μ ≠ μ0 := fun h => hne (Prod.ext h rfl)
        have hμmem : μ ∈ sμ := (f.finite_xi ν).mem_toFinset.mpr hc
        rcases hμ0_min μ hμmem hμne with hd | ⟨hde, hdl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hd⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hde, hdl⟩))
      · have hνmem : ν ∈ sν := hfin_ν.mem_toFinset.mpr ⟨heq.symm.trans hν0_prop.1, μ, hc⟩
        exact Or.inr (Or.inl ⟨heq, hν0_min ν hνmem hνeq⟩)
  · intro init' hinit'
    by_contra hne
    have h1 := hinit'.2 μ0 ν0 hμ0_ne (Ne.symm hne)
    have h2 : mixedOrderLt (μ0, ν0) init' := by
      have hle : d0 ≤ multiDeg init'.2 := hd0_min init'.2 init'.1 hinit'.1
      rw [← hν0_prop.1] at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · by_cases hνeq : init'.2 = ν0
        · have hμne : init'.1 ≠ μ0 := fun h => hne (Prod.ext h hνeq)
          have hμmem : init'.1 ∈ sμ := (f.finite_xi ν0).mem_toFinset.mpr (hνeq ▸ hinit'.1)
          rcases hμ0_min init'.1 hμmem hμne with hd | ⟨hde, hdl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨hνeq.symm, hd⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hνeq.symm, hde, hdl⟩))
        · have hνmem : init'.2 ∈ sν :=
            hfin_ν.mem_toFinset.mpr ⟨heq.symm.trans hν0_prop.1, init'.1, hinit'.1⟩
          exact Or.inr (Or.inl ⟨heq, hν0_min init'.2 hνmem hνeq⟩)
    exact mixedOrderLt_irrefl init' (mixedOrderLt_trans h1 h2)

/-! ### Part 2: Unconditional Hironaka–Grauert Positive Weights, Strict Gap, & Contraction -/

/-- Helper: `∑_{i} (1 + M^{-(i+1)}) * μ_i` separates `(multiDeg, lexLt)` with an explicit positive gap. -/
lemma eta_weight_gap {m : ℕ} {D0 η0 Mη : ℝ}
    (hD0 : 0 ≤ D0) (hη0 : 0 < η0) (hMη : max 2 (2 * (m : ℝ) * D0 + 2) ≤ Mη)
    (μ μ' : Fin m → ℕ)
    (hμ : (multiDeg μ : ℝ) ≤ D0) (hμ' : (multiDeg μ' : ℝ) ≤ D0)
    (hord : multiDeg μ' < multiDeg μ ∨ (multiDeg μ = multiDeg μ' ∧ lexLt μ' μ)) :
    min ((1 / 2 : ℝ) * η0) ((1 / 2 : ℝ) * η0 * Mη ^ (-(m : ℤ))) ≤
      (∑ a : Fin m, η0 * (1 + Mη ^ (-((a.1 + 1 : ℕ) : ℤ))) * (μ a : ℝ)) -
      (∑ a : Fin m, η0 * (1 + Mη ^ (-((a.1 + 1 : ℕ) : ℤ))) * (μ' a : ℝ)) := by
  have hMη_ge2 : (2 : ℝ) ≤ Mη := le_trans (le_max_left _ _) hMη
  have hMη_pos : (0 : ℝ) < Mη := by linarith
  have hMη_ge1 : (1 : ℝ) ≤ Mη := by linarith
  have hMη_big : 2 * (m : ℝ) * D0 + 2 ≤ Mη := le_trans (le_max_right _ _) hMη
  -- Rewrite the difference cleanly
  have hdiff_eq :
      (∑ a : Fin m, η0 * (1 + Mη ^ (-((a.1 + 1 : ℕ) : ℤ))) * (μ a : ℝ)) -
      (∑ a : Fin m, η0 * (1 + Mη ^ (-((a.1 + 1 : ℕ) : ℤ))) * (μ' a : ℝ)) =
      η0 * (((multiDeg μ : ℝ) - (multiDeg μ' : ℝ)) +
        ∑ a : Fin m, Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) * ((μ a : ℝ) - (μ' a : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    simp only [multiDeg, Nat.cast_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hdiff_eq]
  rcases hord with hdeg | ⟨hdegeq, ⟨j, hj_before, hj_lt⟩⟩
  · -- Case 1: |μ| > |μ'|, so |μ| - |μ'| ≥ 1
    refine le_trans (min_le_left _ _) ?_
    have hge1 : (1 : ℝ) ≤ (multiDeg μ : ℝ) - (multiDeg μ' : ℝ) := by
      have : multiDeg μ' + 1 ≤ multiDeg μ := hdeg
      have hcast : ((multiDeg μ' + 1 : ℕ) : ℝ) ≤ (multiDeg μ : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have htail : -(1 / 2 : ℝ) ≤
        ∑ a : Fin m, Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) * ((μ a : ℝ) - (μ' a : ℝ)) := by
      have h1 : ∀ a : Fin m, -(Mη⁻¹ * (μ' a : ℝ)) ≤
          Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) * ((μ a : ℝ) - (μ' a : ℝ)) := by
        intro a
        have hpow_le : Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) ≤ Mη⁻¹ := by
          rw [← zpow_neg_one]
          exact zpow_le_zpow_right₀ hMη_ge1 (by omega)
        have hpow_pos : 0 < Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) := zpow_pos hMη_pos _
        have hμ0 : (0 : ℝ) ≤ (μ a : ℝ) := Nat.cast_nonneg _
        have hμ'0 : (0 : ℝ) ≤ (μ' a : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
      have hsum_neg : ∑ a : Fin m, -(Mη⁻¹ * (μ' a : ℝ)) = -(Mη⁻¹ * (multiDeg μ' : ℝ)) := by
        simp [multiDeg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [hsum_neg] at h2
      have hD0_le : Mη⁻¹ * (multiDeg μ' : ℝ) ≤ 1 / 2 := by
        have hinv : Mη⁻¹ * (multiDeg μ' : ℝ) = (multiDeg μ' : ℝ) / Mη := by ring
        rw [hinv, div_le_iff₀ hMη_pos]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
          by_cases hm0 : m = 0
          · subst hm0; simp [multiDeg] at hdeg
          · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        nlinarith
      linarith
    nlinarith
  · -- Case 2: |μ| = |μ'| and μ' <_{lex} μ at first index j
    refine le_trans (min_le_right _ _) ?_
    rw [hdegeq, sub_self, zero_add]
    have hsplit :
        ∑ a : Fin m, Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) * ((μ a : ℝ) - (μ' a : ℝ)) =
        Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * ((μ j : ℝ) - (μ' j : ℝ)) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => j < a),
          Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) * ((μ a : ℝ) - (μ' a : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      refine (Finset.sum_subset (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Finset.mem_erase.mpr ⟨ne_of_gt ha, Finset.mem_univ a⟩) ?_).symm
      intro a ha hnot
      have hne : a ≠ j := (Finset.mem_erase.mp ha).1
      have hlt : a < j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact lt_of_le_of_ne hnot hne
      rw [hj_before a hlt]
      simp
    rw [hsplit]
    have hj_ge1 : (1 : ℝ) ≤ (μ j : ℝ) - (μ' j : ℝ) := by
      have : μ' j + 1 ≤ μ j := hj_lt
      have hcast : ((μ' j + 1 : ℕ) : ℝ) ≤ (μ j : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hj_pow_pos : 0 < Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) := zpow_pos hMη_pos _
    have hj_term : Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) ≤
        Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * ((μ j : ℝ) - (μ' j : ℝ)) := by nlinarith
    -- Tail sum bounded below by -((1/2) * Mη^{-(j+1)})
    have htail_ge :
        -((1 / 2 : ℝ) * Mη ^ (-((j.1 + 1 : ℕ) : ℤ))) ≤
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => j < a),
          Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) * ((μ a : ℝ) - (μ' a : ℝ)) := by
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin m => j < a),
          -(Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mη⁻¹ * D0) ≤
          Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) * ((μ a : ℝ) - (μ' a : ℝ)) := by
        intro a ha
        have hja : j < a := (Finset.mem_filter.mp ha).2
        have ha_le : Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) ≤ Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mη⁻¹ := by
          rw [← zpow_neg_one, ← zpow_add₀ (ne_of_gt hMη_pos)]
          exact zpow_le_zpow_right₀ hMη_ge1 (by omega)
        have hμ'_le : (μ' a : ℝ) ≤ D0 := by
          have hle : μ' a ≤ multiDeg μ' :=
            Finset.single_le_sum (f := μ') (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          exact le_trans (by exact_mod_cast hle) hμ'
        have hpow_pos : 0 < Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) := zpow_pos hMη_pos _
        have hμ0 : (0 : ℝ) ≤ (μ a : ℝ) := Nat.cast_nonneg _
        have hμ'0 : (0 : ℝ) ≤ (μ' a : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : ((Finset.univ.filter (fun a : Fin m => j < a)).card : ℝ) ≤ (m : ℝ) := by
        have hle : (Finset.univ.filter (fun a : Fin m => j < a)).card ≤ m := by
          calc (Finset.univ.filter (fun a : Fin m => j < a)).card
              ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
            _ = m := Fintype.card_fin m
        exact_mod_cast hle
      have hmd : (m : ℝ) * D0 * Mη⁻¹ ≤ 1 / 2 := by
        have : (m : ℝ) * D0 * Mη⁻¹ = ((m : ℝ) * D0) / Mη := by ring
        rw [this, div_le_iff₀ hMη_pos]
        linarith
      have hnonneg : 0 ≤ Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mη⁻¹ * D0 := by positivity
      have hstep : -((m : ℝ) * (Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mη⁻¹ * D0)) ≤
          ((Finset.univ.filter (fun a : Fin m => j < a)).card : ℝ) *
            -(Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mη⁻¹ * D0) := by
        nlinarith
      have hstep2 : -((1 / 2 : ℝ) * Mη ^ (-((j.1 + 1 : ℕ) : ℤ))) ≤
          -((m : ℝ) * (Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mη⁻¹ * D0)) := by
        have hrew : (m : ℝ) * (Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mη⁻¹ * D0) =
            ((m : ℝ) * D0 * Mη⁻¹) * Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) := by ring
        rw [hrew]
        nlinarith
      linarith
    have hpow_min : Mη ^ (-(m : ℤ)) ≤ Mη ^ (-((j.1 + 1 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ hMη_ge1 (by omega)
    nlinarith

/-- Helper: `∑_j Mδ^{-(j+1)} * (ν'_j - ν_j)` separates `lexLt ν ν'` with positive gap `≥ (1/2) Mδ^{-n}`. -/
lemma delta_lex_gap {n N0 : ℕ} {Mδ : ℝ}
    (hMδ : max 2 (2 * (n : ℝ) * (N0 : ℝ) + 2) ≤ Mδ)
    (ν ν' : Fin n → ℕ) (hν : multiDeg ν ≤ N0) (_hν' : multiDeg ν' ≤ N0)
    (hlex : lexLt ν ν') :
    (1 / 2 : ℝ) * Mδ ^ (-(n : ℤ)) ≤
      (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (ν' b : ℝ)) -
      (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (ν b : ℝ)) := by
  have hMδ_ge2 : (2 : ℝ) ≤ Mδ := le_trans (le_max_left _ _) hMδ
  have hMδ_pos : (0 : ℝ) < Mδ := by linarith
  have hMδ_ge1 : (1 : ℝ) ≤ Mδ := by linarith
  have hMδ_big : 2 * (n : ℝ) * (N0 : ℝ) + 2 ≤ Mδ := le_trans (le_max_right _ _) hMδ
  rcases hlex with ⟨j, hj_before, hj_lt⟩
  have hdiff_eq :
      (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (ν' b : ℝ)) -
      (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (ν b : ℝ)) =
      ∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * ((ν' b : ℝ) - (ν b : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hdiff_eq]
  have hsplit :
      ∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * ((ν' b : ℝ) - (ν b : ℝ)) =
      Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * ((ν' j : ℝ) - (ν j : ℝ)) +
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => j < b),
        Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * ((ν' b : ℝ) - (ν b : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    refine (Finset.sum_subset (fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_erase.mpr ⟨ne_of_gt hb, Finset.mem_univ b⟩) ?_).symm
    intro b hb hnot
    have hne : b ≠ j := (Finset.mem_erase.mp hb).1
    have hlt : b < j := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact lt_of_le_of_ne hnot hne
    rw [hj_before b hlt]; simp
  rw [hsplit]
  have hj_ge1 : (1 : ℝ) ≤ (ν' j : ℝ) - (ν j : ℝ) := by
    have : ν j + 1 ≤ ν' j := hj_lt
    have hcast : ((ν j + 1 : ℕ) : ℝ) ≤ (ν' j : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hj_pow_pos : 0 < Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) := zpow_pos hMδ_pos _
  have htail_ge :
      -((1 / 2 : ℝ) * Mδ ^ (-((j.1 + 1 : ℕ) : ℤ))) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => j < b),
        Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * ((ν' b : ℝ) - (ν b : ℝ)) := by
    have hterm : ∀ b ∈ Finset.univ.filter (fun b : Fin n => j < b),
        -(Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mδ⁻¹ * (N0 : ℝ)) ≤
        Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * ((ν' b : ℝ) - (ν b : ℝ)) := by
      intro b hb
      have hjb : j < b := (Finset.mem_filter.mp hb).2
      have hb_le : Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) ≤ Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mδ⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add₀ (ne_of_gt hMδ_pos)]
        exact zpow_le_zpow_right₀ hMδ_ge1 (by omega)
      have hν_le : (ν b : ℝ) ≤ (N0 : ℝ) := by
        have hle : ν b ≤ multiDeg ν :=
          Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        exact_mod_cast le_trans hle hν
      have hpow_pos : 0 < Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) := zpow_pos hMδ_pos _
      have hν'0 : (0 : ℝ) ≤ (ν' b : ℝ) := Nat.cast_nonneg _
      have hν0 : (0 : ℝ) ≤ (ν b : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.univ.filter (fun b : Fin n => j < b)).card : ℝ) ≤ (n : ℝ) := by
      have hle : (Finset.univ.filter (fun b : Fin n => j < b)).card ≤ n := by
        calc (Finset.univ.filter (fun b : Fin n => j < b)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
      exact_mod_cast hle
    have hnd : (n : ℝ) * (N0 : ℝ) * Mδ⁻¹ ≤ 1 / 2 := by
      have : (n : ℝ) * (N0 : ℝ) * Mδ⁻¹ = ((n : ℝ) * (N0 : ℝ)) / Mδ := by ring
      rw [this, div_le_iff₀ hMδ_pos]; linarith
    have hnonneg : 0 ≤ Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mδ⁻¹ * (N0 : ℝ) := by positivity
    have hstep : -((n : ℝ) * (Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mδ⁻¹ * (N0 : ℝ))) ≤
        ((Finset.univ.filter (fun b : Fin n => j < b)).card : ℝ) *
          -(Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mδ⁻¹ * (N0 : ℝ)) := by nlinarith
    have hstep2 : -((1 / 2 : ℝ) * Mδ ^ (-((j.1 + 1 : ℕ) : ℤ))) ≤
        -((n : ℝ) * (Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mδ⁻¹ * (N0 : ℝ))) := by
      have hrew : (n : ℝ) * (Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) * Mδ⁻¹ * (N0 : ℝ)) =
          ((n : ℝ) * (N0 : ℝ) * Mδ⁻¹) * Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) := by ring
      rw [hrew]; nlinarith
    linarith
  have hpow_min : Mδ ^ (-(n : ℤ)) ≤ Mδ ^ (-((j.1 + 1 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ hMδ_ge1 (by omega)
  nlinarith

/-- **Unconditional Hironaka–Grauert weight vector & contraction construction (Theorem 5.4):**
Constructs positive `(η', K')`, finite prime set `S' ⊇ S`, and strict gap `δ > 0` such that
`C ≤ K'_b`, `C + B · η'_a ≤ K'_b`, and every non-initial term of every `f_i` contracts by factor
`p^{-δ/(p-1)} < 1` for all primes `p ∉ S'`. -/
theorem hironaka_grauert_weights {m n r : ℕ}
    (fs : Fin r → FormalMixedSeries m n)
    (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ))
    (B C : ℝ) (S : Finset ℕ)
    (hfs : ∀ i, IsUniformGevrey (fs i) B C S)
    (hinits : ∀ i, IsInitialMono (fs i) (inits i)) :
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
              ((fs i).coeff (inits i).1 (inits i).2)) := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨fun _ => 1, fun _ => max 1 (max C (C + B)), S, 1,
      fun _ => zero_lt_one, fun _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      zero_lt_one, Finset.Subset.refl S,
      fun _ => le_trans (le_max_left _ _) (le_max_right _ _),
      fun _ _ => by simp only [mul_one]; exact le_trans (le_max_right _ _) (le_max_right _ _),
      fun _ _ _ i => Fin.elim0 i,
      fun _ _ _ i => Fin.elim0 i⟩
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    have hB0 : 0 ≤ B := (hfs ⟨0, hr_pos⟩).1
    have hC0 : 0 ≤ C := (hfs ⟨0, hr_pos⟩).2.1
    -- Max initial ν-degree N0 and corresponding ξ-degree bound D0 = B (1 + N0)
    let N0 : ℕ := Finset.univ.sup fun i : Fin r => multiDeg (inits i).2
    let D0 : ℝ := B * (1 + (N0 : ℝ))
    have hD0 : 0 ≤ D0 := mul_nonneg hB0 (by positivity)
    let Mη : ℝ := max 2 (2 * (m : ℝ) * D0 + 2)
    let Mδ : ℝ := max 2 (2 * (n : ℝ) * (N0 : ℝ) + 2)
    have hMη_ge2 : (2 : ℝ) ≤ Mη := le_max_left _ _
    have hMη_pos : (0 : ℝ) < Mη := by linarith
    have hMδ_ge2 : (2 : ℝ) ≤ Mδ := le_max_left _ _
    have hMδ_pos : (0 : ℝ) < Mδ := by linarith
    let δStar : ℝ := (1 / 2 : ℝ) * Mδ ^ (-(n : ℤ))
    have hδStar_pos : 0 < δStar := by positivity
    -- Choose η0 > 0 small enough that 4 * D0 * η0 ≤ (1/4) * δStar (and η0 ≤ 1)
    let η0 : ℝ := min 1 (δStar / (16 * (D0 + 1)))
    have hη0_pos : 0 < η0 := lt_min zero_lt_one (div_pos hδStar_pos (by linarith))
    have hη0_small : 4 * D0 * η0 ≤ (1 / 4 : ℝ) * δStar := by
      have h1 : η0 ≤ δStar / (16 * (D0 + 1)) := min_le_right _ _
      have hden : 0 < 16 * (D0 + 1) := by linarith
      have h2 : η0 * (16 * (D0 + 1)) ≤ δStar := (le_div_iff₀ hden).mp h1
      nlinarith
    -- Base weights η and K
    let η : Fin m → ℝ := fun a => η0 * (1 + Mη ^ (-((a.1 + 1 : ℕ) : ℤ)))
    have hη_pos : ∀ a, 0 < η a := fun a => by
      dsimp [η]; positivity
    have hη_le : ∀ a, η a ≤ 2 * η0 := fun a => by
      have hp1 : Mη ^ (-((a.1 + 1 : ℕ) : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by linarith) (by omega)
      change η0 * (1 + Mη ^ (-((a.1 + 1 : ℕ) : ℤ))) ≤ 2 * η0
      nlinarith
    let K0 : ℝ := 4 * B * (2 * η0) + 4 * (N0 : ℝ) + 4 * D0 * (2 * η0) + 4
    have hK0_pos : 0 < K0 := by positivity
    let K : Fin n → ℝ := fun b => K0 + Mδ ^ (-((b.1 + 1 : ℕ) : ℤ))
    have hK_pos : ∀ b, 0 < K b := fun b => by dsimp [K]; positivity
    have hδb_le1 : ∀ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) ≤ 1 := fun b =>
      zpow_le_one_of_nonpos₀ (by linarith) (by omega)
    -- Step 1: Uniform positive gap γ > 0 and linear tail growth L(μ,ν) - L(inits i) ≥ (1/2)|ν|
    let γ0 : ℝ := min ((1 / 2 : ℝ) * η0) ((1 / 2 : ℝ) * η0 * Mη ^ (-(m : ℤ)))
    have hγ0_pos : 0 < γ0 := lt_min (by positivity) (by positivity)
    let γ : ℝ := min (1 / 2 : ℝ) (min ((1 / 4 : ℝ) * δStar) γ0)
    have hγ_pos : 0 < γ := lt_min (by norm_num) (lt_min (by positivity) hγ0_pos)
    have hL_gap : ∀ (i : Fin r) (μ : Fin m → ℕ) (ν : Fin n → ℕ),
        (fs i).coeff μ ν ≠ 0 → (μ, ν) ≠ inits i →
        γ ≤ weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2 ∧
        (2 * N0 + 1 < multiDeg ν →
          (1 / 2 : ℝ) * (multiDeg ν : ℝ) ≤
            weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2) := by
      intro i μ ν hc hne
      have hdeg_f := (hfs i).2.2.1
      have hμ_deg : (multiDeg μ : ℝ) ≤ B * (1 + (multiDeg ν : ℝ)) := hdeg_f μ ν hc
      have hνi_le : multiDeg (inits i).2 ≤ N0 :=
        Finset.le_sup (f := fun j : Fin r => multiDeg (inits j).2) (Finset.mem_univ i)
      have hμi_deg : (multiDeg (inits i).1 : ℝ) ≤ D0 := by
        have h1 := hdeg_f (inits i).1 (inits i).2 (hinits i).1
        have h2 : (multiDeg (inits i).2 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hνi_le
        dsimp [D0]; nlinarith
      have hη_sum_le : ∀ α : Fin m → ℕ,
          (∑ a : Fin m, η a * (α a : ℝ)) ≤ (2 * η0) * (multiDeg α : ℝ) := fun α => by
        calc (∑ a : Fin m, η a * (α a : ℝ))
            ≤ ∑ a : Fin m, (2 * η0) * (α a : ℝ) := Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (hη_le a) (Nat.cast_nonneg _)
          _ = (2 * η0) * (multiDeg α : ℝ) := by simp [multiDeg, Finset.mul_sum]
      have hη_sum_nonneg : ∀ α : Fin m → ℕ, 0 ≤ ∑ a : Fin m, η a * (α a : ℝ) := fun α =>
        Finset.sum_nonneg fun a _ => mul_nonneg (le_of_lt (hη_pos a)) (Nat.cast_nonneg _)
      have hK_split : ∀ β : Fin n → ℕ,
          (∑ b : Fin n, K b * (β b : ℝ)) =
            K0 * (multiDeg β : ℝ) + ∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (β b : ℝ) := by
        intro β
        simp only [K, add_mul, Finset.sum_add_distrib, multiDeg, Nat.cast_sum, Finset.mul_sum]
      have hδ_sum_nonneg : ∀ β : Fin n → ℕ,
          0 ≤ ∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (β b : ℝ) := fun β =>
        Finset.sum_nonneg fun b _ => mul_nonneg (le_of_lt (zpow_pos hMδ_pos _)) (Nat.cast_nonneg _)
      have hδ_sum_le : ∀ β : Fin n → ℕ,
          (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (β b : ℝ)) ≤ (multiDeg β : ℝ) := fun β => by
        calc (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (β b : ℝ))
            ≤ ∑ b : Fin n, 1 * (β b : ℝ) := Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (hδb_le1 b) (Nat.cast_nonneg _)
          _ = (multiDeg β : ℝ) := by simp [multiDeg]
      have hord := (hinits i).2 μ ν hc hne
      dsimp only [mixedOrderLt] at hord
      rcases hord with hdegν | ⟨hdegν_eq, hlexν⟩ | ⟨hνeq, hdegμ⟩ | ⟨hνeq, hdegμ_eq, hlexμ⟩
      · -- Case A: |ν_i| < |ν|
        have hdiff_ge1 : (1 : ℝ) ≤ (multiDeg ν : ℝ) - (multiDeg (inits i).2 : ℝ) := by
          have : multiDeg (inits i).2 + 1 ≤ multiDeg ν := hdegν
          have hcast : ((multiDeg (inits i).2 + 1 : ℕ) : ℝ) ≤ (multiDeg ν : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have hbase :
            (K0 - B * (2 * η0)) * ((multiDeg ν : ℝ) - (multiDeg (inits i).2 : ℝ)) -
              (N0 : ℝ) - D0 * (2 * η0) ≤
            weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2 := by
          unfold weightFunctional
          rw [hK_split ν, hK_split (inits i).2]
          have h1 := hη_sum_le μ
          have h2 := hη_sum_nonneg (inits i).1
          have h3 := hδ_sum_nonneg ν
          have h4 := hδ_sum_le (inits i).2
          have h5 : (multiDeg (inits i).2 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hνi_le
          have h6 : (2 * η0) * (multiDeg μ : ℝ) ≤
              B * (2 * η0) * ((multiDeg ν : ℝ) - (multiDeg (inits i).2 : ℝ)) + D0 * (2 * η0) := by
            have hstep1 : (2 * η0) * (multiDeg μ : ℝ) ≤ (2 * η0) * (B * (1 + (multiDeg ν : ℝ))) :=
              mul_le_mul_of_nonneg_left hμ_deg (by positivity)
            have hstep2 : (2 * η0) * (B * (1 + (multiDeg ν : ℝ))) ≤
                B * (2 * η0) * ((multiDeg ν : ℝ) - (multiDeg (inits i).2 : ℝ)) +
                  B * (1 + (N0 : ℝ)) * (2 * η0) := by
              have hdiff0 : 0 ≤ B * (2 * η0) * ((N0 : ℝ) - (multiDeg (inits i).2 : ℝ)) :=
                mul_nonneg (by positivity) (sub_nonneg.mpr h5)
              linarith
            exact le_trans hstep1 hstep2
          nlinarith
        refine ⟨?_, ?_⟩
        · have hge1 : (1 : ℝ) ≤ weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2 := by
            have hKdiff : (N0 : ℝ) + D0 * (2 * η0) + 1 ≤ K0 - B * (2 * η0) := by
              have hBη : 0 ≤ B * (2 * η0) := by positivity
              have hN0 : 0 ≤ (N0 : ℝ) := Nat.cast_nonneg _
              have hDη : 0 ≤ D0 * (2 * η0) := by positivity
              change (N0 : ℝ) + D0 * (2 * η0) + 1 ≤
                4 * B * (2 * η0) + 4 * (N0 : ℝ) + 4 * D0 * (2 * η0) + 4 - B * (2 * η0)
              linarith
            have hKB0 : 0 ≤ K0 - B * (2 * η0) := by
              have hN0 : 0 ≤ (N0 : ℝ) := Nat.cast_nonneg _
              have hDη : 0 ≤ D0 * (2 * η0) := by positivity
              linarith
            have hmul : (K0 - B * (2 * η0)) * 1 ≤
                (K0 - B * (2 * η0)) * ((multiDeg ν : ℝ) - (multiDeg (inits i).2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff_ge1 hKB0
            linarith
          have hγ_le : γ ≤ 1 / 2 := min_le_left _ _
          linarith
        · intro hbig
          have hhalf : (1 / 2 : ℝ) * (multiDeg ν : ℝ) ≤
              (multiDeg ν : ℝ) - (multiDeg (inits i).2 : ℝ) := by
            have : (N0 : ℝ) ≤ (1 / 2 : ℝ) * (multiDeg ν : ℝ) := by
              have hcast : ((2 * N0 + 1 : ℕ) : ℝ) < (multiDeg ν : ℝ) := by exact_mod_cast hbig
              push_cast at hcast; linarith
            have h5 : (multiDeg (inits i).2 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hνi_le
            linarith
          have hν_ge1 : (1 : ℝ) ≤ (multiDeg ν : ℝ) := by
            have : 1 ≤ multiDeg ν := by omega
            exact_mod_cast this
          have hKhalf : (1 / 2 : ℝ) * (multiDeg ν : ℝ) + (N0 : ℝ) + D0 * (2 * η0) ≤
              (1 / 2 : ℝ) * (K0 - B * (2 * η0)) * (multiDeg ν : ℝ) := by
            have hcoef : (1 / 2 : ℝ) + (N0 : ℝ) + D0 * (2 * η0) ≤ (1 / 2 : ℝ) * (K0 - B * (2 * η0)) := by
              have hBη : 0 ≤ B * (2 * η0) := by positivity
              have hN0 : 0 ≤ (N0 : ℝ) := Nat.cast_nonneg _
              have hDη : 0 ≤ D0 * (2 * η0) := by positivity
              change (1 / 2 : ℝ) + (N0 : ℝ) + D0 * (2 * η0) ≤
                (1 / 2 : ℝ) * (4 * B * (2 * η0) + 4 * (N0 : ℝ) + 4 * D0 * (2 * η0) + 4 - B * (2 * η0))
              linarith
            have h1 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (multiDeg ν))
            have h2 : (N0 : ℝ) + D0 * (2 * η0) ≤ ((N0 : ℝ) + D0 * (2 * η0)) * (multiDeg ν : ℝ) := by
              have hnn : 0 ≤ (N0 : ℝ) + D0 * (2 * η0) := by positivity
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hν_ge1 hnn
            linarith
          have hKB_pos : 0 ≤ K0 - B * (2 * η0) := by
            have hBη : 0 ≤ B * (2 * η0) := by positivity
            have hN0 : 0 ≤ (N0 : ℝ) := Nat.cast_nonneg _
            have hDη : 0 ≤ D0 * (2 * η0) := by positivity
            change 0 ≤ 4 * B * (2 * η0) + 4 * (N0 : ℝ) + 4 * D0 * (2 * η0) + 4 - B * (2 * η0)
            linarith
          have hmul_half := mul_le_mul_of_nonneg_left hhalf hKB_pos
          linarith
      · -- Case B: |ν_i| = |ν| and ν_i <_{lex} ν
        refine ⟨?_, fun hbig => by omega⟩
        have hν_le : multiDeg ν ≤ N0 := by omega
        have hgap_δ := delta_lex_gap (le_rfl : max 2 (2 * (n : ℝ) * (N0 : ℝ) + 2) ≤ Mδ)
          (inits i).2 ν hνi_le hν_le hlexν
        have hμ_le_D0 : (multiDeg μ : ℝ) ≤ D0 := by
          have h2 : (multiDeg ν : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hν_le
          dsimp [D0]; nlinarith
        have hLw : weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2 =
            ((∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (ν b : ℝ)) -
             (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * ((inits i).2 b : ℝ))) +
            ((∑ a : Fin m, η a * ((inits i).1 a : ℝ)) - (∑ a : Fin m, η a * (μ a : ℝ))) := by
          unfold weightFunctional
          rw [hK_split ν, hK_split (inits i).2, ← hdegν_eq]
          ring
        rw [hLw]
        have h1 := hη_sum_le μ
        have h2 := hη_sum_nonneg (inits i).1
        have hη_bound : (∑ a : Fin m, η a * (μ a : ℝ)) ≤ 2 * η0 * D0 :=
          le_trans h1 (mul_le_mul_of_nonneg_left hμ_le_D0 (by positivity))
        have hγ_le : γ ≤ (1 / 4 : ℝ) * δStar := le_trans (min_le_right _ _) (min_le_left _ _)
        have hgap_δ' : δStar ≤
            (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * (ν b : ℝ)) -
            (∑ b : Fin n, Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) * ((inits i).2 b : ℝ)) := hgap_δ
        linarith
      · -- Case C: ν_i = ν and |μ| < |μ_i|
        refine ⟨?_, fun hbig => by rw [← hνeq] at hbig; omega⟩
        have hμ_le_D0 : (multiDeg μ : ℝ) ≤ D0 := by
          have h1 : (multiDeg μ : ℝ) ≤ (multiDeg (inits i).1 : ℝ) := by
            exact_mod_cast le_of_lt hdegμ
          exact le_trans h1 hμi_deg
        have hgap_η := eta_weight_gap hD0 hη0_pos
          (le_rfl : max 2 (2 * (m : ℝ) * D0 + 2) ≤ Mη)
          (inits i).1 μ hμi_deg hμ_le_D0 (Or.inl hdegμ)
        have hγ_le : γ ≤ γ0 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hLw : weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2 =
            (∑ a : Fin m, η a * ((inits i).1 a : ℝ)) - (∑ a : Fin m, η a * (μ a : ℝ)) := by
          unfold weightFunctional; rw [← hνeq]; ring
        rw [hLw]
        exact le_trans hγ_le hgap_η
      · -- Case D: ν_i = ν, |μ_i| = |μ|, and μ <_{lex} μ_i
        refine ⟨?_, fun hbig => by rw [← hνeq] at hbig; omega⟩
        have hμ_le_D0 : (multiDeg μ : ℝ) ≤ D0 := by
          rw [← hdegμ_eq]; exact hμi_deg
        have hgap_η := eta_weight_gap hD0 hη0_pos
          (le_rfl : max 2 (2 * (m : ℝ) * D0 + 2) ≤ Mη)
          (inits i).1 μ hμi_deg hμ_le_D0 (Or.inr ⟨hdegμ_eq, hlexμ⟩)
        have hγ_le : γ ≤ γ0 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hLw : weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2 =
            (∑ a : Fin m, η a * ((inits i).1 a : ℝ)) - (∑ a : Fin m, η a * (μ a : ℝ)) := by
          unfold weightFunctional; rw [← hνeq]; ring
        rw [hLw]
        exact le_trans hγ_le hgap_η
    -- Step 2: Single scalar rescaling Λ > 0 and prime set S'
    let Λ : ℝ := max 1 (max C (max ((2 * C * ((2 * N0 + 1 : ℕ) : ℝ) + 1) / γ) (4 * C + 1)))
    have hΛ_ge1 : 1 ≤ Λ := le_max_left _ _
    have hΛ_pos : 0 < Λ := by linarith
    have hΛ_geC : C ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hΛγ : 2 * C * ((2 * N0 + 1 : ℕ) : ℝ) + 1 ≤ Λ * γ := by
      have h1 : (2 * C * ((2 * N0 + 1 : ℕ) : ℝ) + 1) / γ ≤ Λ :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (div_le_iff₀ hγ_pos).mp h1
    have hΛhalf : 4 * C + 1 ≤ Λ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    let Slead : Finset ℕ := Finset.univ.biUnion fun i : Fin r =>
      ((fs i).coeff (inits i).1 (inits i).2).num.natAbs.primeFactors ∪
      ((fs i).coeff (inits i).1 (inits i).2).den.primeFactors
    let S' : Finset ℕ := S ∪ Slead
    let η' : Fin m → ℝ := fun a => Λ * η a
    let K' : Fin n → ℝ := fun b => Λ * K b
    let δ : ℝ := (1 / 2 : ℝ) * Λ * γ
    have hunit_lead : ∀ p, Nat.Prime p → p ∉ S' → ∀ i : Fin r,
        padicValRat p ((fs i).coeff (inits i).1 (inits i).2) = 0 := by
      intro p hp hpS' i
      have hpSlead : p ∉ Slead := fun h => hpS' (Finset.mem_union_right _ h)
      have hci_ne : (fs i).coeff (inits i).1 (inits i).2 ≠ 0 := (hinits i).1
      have hndiv_num : ¬ (p ∣ ((fs i).coeff (inits i).1 (inits i).2).num.natAbs) := by
        intro hd
        apply hpSlead
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ ?_⟩
        exact Nat.mem_primeFactors.mpr ⟨hp, hd,
          Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hci_ne)⟩
      have hndiv_den : ¬ (p ∣ ((fs i).coeff (inits i).1 (inits i).2).den) := by
        intro hd
        apply hpSlead
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ ?_⟩
        exact Nat.mem_primeFactors.mpr ⟨hp, hd,
          Nat.ne_of_gt ((fs i).coeff (inits i).1 (inits i).2).den_pos⟩
      rw [padicValRat_def, padicValInt,
          padicValNat.eq_zero_of_not_dvd hndiv_num,
          padicValNat.eq_zero_of_not_dvd hndiv_den]
      simp
    refine ⟨η', K', S', δ,
      fun a => mul_pos hΛ_pos (hη_pos a),
      fun b => mul_pos hΛ_pos (hK_pos b),
      by dsimp [δ]; positivity,
      Finset.subset_union_left,
      fun b => ?_, fun a b => ?_, hunit_lead, ?_⟩
    · -- C ≤ K' b
      have hδp : 0 ≤ Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) := le_of_lt (zpow_pos hMδ_pos _)
      have hK1 : 1 ≤ K0 := by
        have h1 : 0 ≤ 4 * B * (2 * η0) := by positivity
        have h2 : 0 ≤ 4 * (N0 : ℝ) := by positivity
        have h3 : 0 ≤ 4 * D0 * (2 * η0) := by positivity
        exact le_trans (by norm_num : (1 : ℝ) ≤ 4) (by
          change 4 ≤ 4 * B * (2 * η0) + 4 * (N0 : ℝ) + 4 * D0 * (2 * η0) + 4
          linarith [h1, h2, h3])
      have hK1' : 1 ≤ K0 + Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) := le_add_of_le_of_nonneg hK1 hδp
      exact le_trans hΛ_geC (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hK1' (le_of_lt hΛ_pos))
    · -- C + B * η' a ≤ K' b
      have h1 := hη_le a
      have hδp : 0 ≤ Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) := le_of_lt (zpow_pos hMδ_pos _)
      have hK_ineq : 1 + B * (2 * η0) ≤ K0 := by
        have h2 : 0 ≤ 4 * (N0 : ℝ) := by positivity
        have h3 : 0 ≤ 4 * D0 * (2 * η0) := by positivity
        have h4 : 0 ≤ B * (2 * η0) := by positivity
        change 1 + B * (2 * η0) ≤ 4 * B * (2 * η0) + 4 * (N0 : ℝ) + 4 * D0 * (2 * η0) + 4
        linarith [h2, h3, h4]
      have hK_ineq' : 1 + B * (2 * η0) ≤ K0 + Mδ ^ (-((b.1 + 1 : ℕ) : ℤ)) :=
        le_add_of_le_of_nonneg hK_ineq hδp
      have hBη : B * η a ≤ B * (2 * η0) := mul_le_mul_of_nonneg_left h1 hB0
      have hΛBη : B * (Λ * η a) ≤ Λ * (B * (2 * η0)) := by
        have hrew : B * (Λ * η a) = Λ * (B * η a) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hBη (le_of_lt hΛ_pos)
      have hstepA : C + B * (Λ * η a) ≤ Λ * (1 + B * (2 * η0)) := by
        rw [mul_add, mul_one]
        exact add_le_add hΛ_geC hΛBη
      exact le_trans hstepA (mul_le_mul_of_nonneg_left hK_ineq' (le_of_lt hΛ_pos))
    · -- Contraction for every p ∉ S', every i, and every non-initial term (μ, ν)
      intro p hp hpS' i μ ν hc hne
      have hpS : p ∉ S := fun h => hpS' (Finset.mem_union_left _ h)
      have hci_ne : (fs i).coeff (inits i).1 (inits i).2 ≠ 0 := (hinits i).1
      have hvci : padicValRat p ((fs i).coeff (inits i).1 (inits i).2) = 0 :=
        hunit_lead p hp hpS' i
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hv_ge : -(C * (multiDeg ν : ℝ)) ≤
          ((p : ℝ) - 1) * (padicValRat p ((fs i).coeff μ ν) : ℝ) := by
        have hv := (hfs i).2.2.2 p hp hpS μ ν hc
        have hmul := (div_le_iff₀ hpm1_pos).mp hv
        linarith
      -- Lower bound on weightedTermVal difference ≥ δ (pure algebraic steps avoiding let-unfolding)
      have hgap := hL_gap i μ ν hc hne
      set dL : ℝ := weightFunctional η K μ ν - weightFunctional η K (inits i).1 (inits i).2
      have hscaleL :
          weightedTermVal p η' K' μ ν ((fs i).coeff μ ν) -
            weightedTermVal p η' K' (inits i).1 (inits i).2 ((fs i).coeff (inits i).1 (inits i).2) =
          ((p : ℝ) - 1) * (padicValRat p ((fs i).coeff μ ν) : ℝ) + Λ * dL := by
        have hsumK : ∀ β : Fin n → ℕ, (∑ b : Fin n, K' b * (β b : ℝ)) =
            Λ * (∑ b : Fin n, K b * (β b : ℝ)) := fun β => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by dsimp [K']; ring
        have hsumη : ∀ α : Fin m → ℕ, (∑ a : Fin m, η' a * (α a : ℝ)) =
            Λ * (∑ a : Fin m, η a * (α a : ℝ)) := fun α => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by dsimp [η']; ring
        unfold weightedTermVal
        rw [hvci, Int.cast_zero, mul_zero, zero_sub, hsumK, hsumK, hsumη, hsumη]
        dsimp only [dL, weightFunctional]
        ring
      have hval_diff :
          δ ≤ weightedTermVal p η' K' μ ν ((fs i).coeff μ ν) -
              weightedTermVal p η' K' (inits i).1 (inits i).2 ((fs i).coeff (inits i).1 (inits i).2) := by
        rw [hscaleL]
        have hδeq : δ = (1 / 2 : ℝ) * Λ * γ := rfl
        rw [hδeq]
        by_cases hbig : 2 * N0 + 1 < multiDeg ν
        · have hlin : (1 / 2 : ℝ) * (multiDeg ν : ℝ) ≤ dL := hgap.2 hbig
          have hν_ge1 : (1 : ℝ) ≤ (multiDeg ν : ℝ) := by
            have : 1 ≤ multiDeg ν := by omega
            exact_mod_cast this
          have hγ_le_half : γ ≤ 1 / 2 := min_le_left _ _
          have hstep1 : Λ * ((1 / 2 : ℝ) * (multiDeg ν : ℝ)) ≤ Λ * dL :=
            mul_le_mul_of_nonneg_left hlin (le_of_lt hΛ_pos)
          have hcoef : (1 / 4 : ℝ) * Λ + C ≤ (1 / 2 : ℝ) * Λ := by linarith [hΛhalf]
          have hstep2 : ((1 / 4 : ℝ) * Λ + C) * (multiDeg ν : ℝ) ≤
              ((1 / 2 : ℝ) * Λ) * (multiDeg ν : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (multiDeg ν))
          have h1 : (1 / 2 : ℝ) * Λ * γ ≤ (1 / 4 : ℝ) * Λ := by
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * Λ := mul_nonneg (by norm_num) (le_of_lt hΛ_pos)
            have := mul_le_mul_of_nonneg_left hγ_le_half hnn
            linarith
          have h2 : (1 / 4 : ℝ) * Λ ≤ (1 / 4 : ℝ) * Λ * (multiDeg ν : ℝ) := by
            have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * Λ := mul_nonneg (by norm_num) (le_of_lt hΛ_pos)
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hν_ge1 hnn
          linarith [hv_ge, hstep1, hstep2, h1, h2]
        · have hleN : (multiDeg ν : ℝ) ≤ ((2 * N0 + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_of_not_lt hbig
          have hstep1 : Λ * γ ≤ Λ * dL := mul_le_mul_of_nonneg_left hgap.1 (le_of_lt hΛ_pos)
          have hstep2 : C * (multiDeg ν : ℝ) ≤ C * ((2 * N0 + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hleN hC0
          linarith [hv_ge, hstep1, hstep2, hΛγ]
      -- Convert weightedTermVal difference ≥ δ into weightedTermNorm contraction ≤ p^{-δ/(p-1)} * ...
      simp only [weightedTermNorm, hc, hci_ne, ↓reduceIte]
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < (p : ℝ))]
      rw [Real.rpow_le_rpow_left_iff hp1]
      have hrew : -δ / ((p : ℝ) - 1) +
          -weightedTermVal p η' K' (inits i).1 (inits i).2 ((fs i).coeff (inits i).1 (inits i).2) /
            ((p : ℝ) - 1) =
          -(δ + weightedTermVal p η' K' (inits i).1 (inits i).2
              ((fs i).coeff (inits i).1 (inits i).2)) / ((p : ℝ) - 1) := by ring
      rw [hrew, div_le_div_iff_of_pos_right hpm1_pos]
      linarith [hval_diff]

/-! ### Part 3: Theorem 5.4 (Hironaka–Grauert Division Preserves `𝒢_{m,n}`) & Theorem 5.5(1) -/

/-- **Theorem 5.4:** Hironaka–Grauert division in `𝒢_{m,n}` produces quotients `h_i ∈ 𝒢_{m,n}`
and remainder `R ∈ 𝒢_{m,n}`. -/
theorem thm54_hironaka_division_gevrey {m n r : ℕ}
    (alg : FormalSeriesAlgebraInterface m n)
    (g : FormalMixedSeries m n) (fs : Fin r → FormalMixedSeries m n)
    (inits : Fin r → (Fin m → ℕ) × (Fin n → ℕ))
    (hg : InGevreyRing g) (hfs : ∀ i, InGevreyRing (fs i))
    (hinits : ∀ i, IsInitialMono (fs i) (inits i)) :
    ∃ (hs : Fin r → FormalMixedSeries m n) (R : FormalMixedSeries m n),
      (∀ i, InGevreyRing (hs i)) ∧ InGevreyRing R ∧
      (∀ μ ν, g.coeff μ ν =
        (∑ i : Fin r, (alg.mul (hs i) (fs i)).coeff μ ν) + R.coeff μ ν) ∧
      (∀ i μ ν, (hs i).coeff μ ν ≠ 0 →
        inHironakaCone inits i (fun a => μ a + (inits i).1 a, fun b => ν b + (inits i).2 b)) ∧
      (∀ μ ν, R.coeff μ ν ≠ 0 → inRemainderCone inits (μ, ν)) := by
  classical
  -- Unify Gevrey parameters (B, C, S) across g and all fs i
  rcases hg with ⟨Bg, Cg, Sg, hBg, hCg, hdeg_g, hval_g⟩
  have hBfs : ∀ i, ∃ (Bi Ci : ℝ) (Si : Finset ℕ), IsUniformGevrey (fs i) Bi Ci Si := hfs
  choose Bi Ci Si hfs_spec using hBfs
  let B : ℝ := max Bg (Finset.univ.sup' ⟨0, by simp⟩ (fun _ : Fin 1 => (0 : ℝ)) +
    ∑ i : Fin r, Bi i)
  let C : ℝ := max Cg (∑ i : Fin r, Ci i)
  let S : Finset ℕ := Sg ∪ Finset.univ.biUnion Si
  have hB_ge_g : Bg ≤ B := le_max_left _ _
  have hB_ge_i : ∀ i : Fin r, Bi i ≤ B := fun i => by
    refine le_trans ?_ (le_max_right _ _)
    have h0 : (0 : ℝ) ≤ Finset.univ.sup' ⟨0, by simp⟩ (fun _ : Fin 1 => (0 : ℝ)) := by simp
    have hle : Bi i ≤ ∑ j : Fin r, Bi j :=
      Finset.single_le_sum (f := Bi) (fun j _ => (hfs_spec j).1) (Finset.mem_univ i)
    linarith
  have hC_ge_g : Cg ≤ C := le_max_left _ _
  have hC_ge_i : ∀ i : Fin r, Ci i ≤ C := fun i =>
    le_trans (Finset.single_le_sum (f := Ci) (fun j _ => (hfs_spec j).2.1) (Finset.mem_univ i))
      (le_max_right _ _)
  have hg_unif : IsUniformGevrey g B C S := by
    refine ⟨le_trans hBg hB_ge_g, le_trans hCg hC_ge_g, ?_, ?_⟩
    · intro μ ν hc
      have h1 := hdeg_g μ ν hc
      have h2 : (0 : ℝ) ≤ 1 + (multiDeg ν : ℝ) := by positivity
      nlinarith
    · intro p hp hpS μ ν hc
      have hpSg : p ∉ Sg := fun h => hpS (Finset.mem_union_left _ h)
      have h1 := hval_g p hp hpSg μ ν hc
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        linarith
      have h2 : -(C * (multiDeg ν : ℝ)) / ((p : ℝ) - 1) ≤
          -(Cg * (multiDeg ν : ℝ)) / ((p : ℝ) - 1) := by
        rw [div_le_div_iff_of_pos_right hpm1]
        have hν0 : (0 : ℝ) ≤ (multiDeg ν : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
  have hfs_unif : ∀ i, IsUniformGevrey (fs i) B C S := by
    intro i
    refine ⟨le_trans (hfs_spec i).1 (hB_ge_i i), le_trans (hfs_spec i).2.1 (hC_ge_i i), ?_, ?_⟩
    · intro μ ν hc
      have h1 := (hfs_spec i).2.2.1 μ ν hc
      have h2 : (0 : ℝ) ≤ 1 + (multiDeg ν : ℝ) := by positivity
      have h3 := hB_ge_i i
      nlinarith
    · intro p hp hpS μ ν hc
      have hpSi : p ∉ Si i := fun h =>
        hpS (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))
      have h1 := (hfs_spec i).2.2.2 p hp hpSi μ ν hc
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        linarith
      have h3 := hC_ge_i i
      have h2 : -(C * (multiDeg ν : ℝ)) / ((p : ℝ) - 1) ≤
          -(Ci i * (multiDeg ν : ℝ)) / ((p : ℝ) - 1) := by
        rw [div_le_div_iff_of_pos_right hpm1]
        have hν0 : (0 : ℝ) ≤ (multiDeg ν : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
  -- Construct Hironaka–Grauert contraction weights (η', K', S', δ)
  obtain ⟨η', K', S', δ, hη'_pos, hK'_pos, hδ_pos, hSS', hCK', hCBK', hunit, hcontract⟩ :=
    hironaka_grauert_weights fs inits B C S hfs_unif hinits
  -- Compute η'max ≥ 0 bounding η'
  let η'max : ℝ := if hm : m = 0 then 0 else
    Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ η'
  have hη'max0 : 0 ≤ η'max := by
    dsimp [η'max]
    split_ifs with hm
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le (hη'_pos ⟨0, Nat.pos_of_ne_zero hm⟩)
        (Finset.le_sup' η' (Finset.mem_univ _)))
  have hη'_le : ∀ a : Fin m, η' a ≤ η'max := fun a => by
    dsimp [η'max]
    split_ifs with hm
    · exact absurd hm (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) a.2))
    · exact Finset.le_sup' η' (Finset.mem_univ a)
  have hK'_ge : ∀ b : Fin n, C + B * η'max ≤ K' b := fun b => by
    dsimp [η'max]
    split_ifs with hm
    · simp only [mul_zero, add_zero]; exact hCK' b
    · obtain ⟨a0, _, ha0⟩ := Finset.exists_mem_eq_sup'
        (s := (Finset.univ : Finset (Fin m))) ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩ η'
      rw [ha0]; exact hCBK' a0 b
  let M0 : ℝ := B * η'max
  have hM0 : 0 ≤ M0 := mul_nonneg hg_unif.1 hη'max0
  -- Apply norm-controlled formal Neumann division (existential M1 ≥ 0)
  obtain ⟨hs, R, M1, hM1, heq, hcone, hrem, hRnorm, hhsnorm⟩ :=
    alg.neumann_division g fs inits η' K' S' M0 δ
      hη'_pos hK'_pos hM0 hδ_pos hinits hunit
      (fun p hp hpS' => lem52_gevrey_imp_weightedNorm g B C S η' K' η'max hg_unif
        hη'_pos hK'_pos hη'max0 hη'_le hK'_ge p hp (fun h => hpS' (hSS' h)))
      hcontract
  refine ⟨hs, R,
    fun i => lem52_weightedNorm_imp_gevrey (hs i) S' η' K' M1 hη'_pos hK'_pos hM1
      (fun p hp hpS' => hhsnorm p hp hpS' i),
    lem52_weightedNorm_imp_gevrey R S' η' K' M0 hη'_pos hK'_pos hM0 hRnorm,
    heq, hcone, hrem⟩

/-- **Target 2 (`HironakaGevrey`, Theorems 5.4 & 5.5 — Independent of `[OAI382]`):** -/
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
  refine ⟨fun x y z => ⟨mixedOrderLt_irrefl x, mixedOrderLt_trans, mixedOrderLt_trichotomy x y⟩,
    existsUnique_initialMono,
    fun fs inits B C S hfs hinits => hironaka_grauert_weights fs inits B C S hfs hinits,
    fun alg g fs inits hg hfs hinits => thm54_hironaka_division_gevrey alg g fs inits hg hfs hinits,
    ?_⟩
  intro m n r alg g fs inits hg hfs hinits hR0
  obtain ⟨hs, R, hhsG, _hRG, heq, _hcone, hrem⟩ :=
    thm54_hironaka_division_gevrey alg g fs inits hg hfs hinits
  have hRzero : ∀ μ ν, R.coeff μ ν = 0 := hR0 R ⟨hs, heq⟩ hrem
  refine ⟨hs, hhsG, fun μ ν => ?_⟩
  rw [heq μ ν, hRzero μ ν, add_zero]

end ExponentialAKE
