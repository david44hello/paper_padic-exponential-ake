/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core
public import ExponentialAKE.Theorem1_LocalPadic
public import ExponentialAKE.Theorem4_5LargePrime

/-!
# Section 8: Full Uniform Decidability Across All Primes (Theorem 5(2)) & Joint Consistency Witnesses

This module proves Theorem 5(2) (`thm5_2_from_transfer`) of
*One Algorithm Decides p-Adic Exponential Fields Across All Primes* by wiring:
- Theorem 5(1)'s computable large-prime transfer `spec : LargePrimeTransferSpec axFF` (supplied
  independently of `[OAI382]` by Section 7–8 Theorem 5(1)),
- Ax's prime-finite-field decision interface `axFF : AxFiniteFieldInterface` (`[Ax68, Thm 13'']`), and
- Uniform fixed-prime Theorem 1 (`target8_thm1_local_padic_decidability`),

to prove all four genuine Mathlib `ComputablePred` / `Computable` results for both
`(ℚ_p, +, ·, exp_p|_{𝒟_{ℚ_p}})` and `(ℤ_p, +, ·, E_p)` (`c_2 = 4` at `p = 2`):
1. Single joint `(p, φ)` decision algorithm (branching at `p > P(φ)` vs. `p ≤ P(φ)`);
2. Single decision algorithm for **all** primes `p`;
3. Single decision algorithm for **all sufficiently large** primes `p` plus a genuine
   `Computable` explicit threshold `P_0(φ)` built via `Computable.find` (`Nat.find`) with no
   pre-assumed cutoff (satisfying `P_0(φ) ≥ P(φ)` and holding for all primes `p > P_0(φ)` on the
   cofinite YES branch, returning `0` on the NO branch);
4. Single decision algorithm for **infinitely many** primes `p`.

We also provide **joint `Nonempty` consistency witnesses** proving that the combined hypothesis
tuple `(axFF, spec, tower, schanuel, loc, cp, hQpAgree, hZpAgree)` is simultaneously satisfiable.
-/

@[expose] public section

namespace ExponentialAKE

/-! ### Unified Uniform-All-Primes Decision Engine (Applied to Both `ℚ_p` and `ℤ_p`) -/

theorem uniform_all_primes_of_transfer
    (axFF : AxFiniteFieldInterface)
    (holds : ℕ → ℕ → Prop)
    (neg : ℕ → ℕ)
    (hneg_comp : Computable neg)
    (hholds_neg : ∀ p φ, p.Prime → (holds p (neg φ) ↔ ¬ holds p φ))
    (transfer : ℕ → ℕ × ℕ)
    (htransfer_comp : Computable transfer)
    (htransfer_iff : ∀ φ p, p.Prime → (transfer φ).2 < p → (holds p φ ↔ axFF.fpHolds p (transfer φ).1))
    (hloc : ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ holds s.1 s.2)) :
    -- (1) Joint (p, φ) ComputablePred
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ holds s.1 s.2) ∧
    -- (2) All primes p
    ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → holds p φ) ∧
    -- (3) Cofinitely many primes p + explicit Computable P_0(φ)
    ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → holds p φ) ∧
    (∃ P0 : ℕ → ℕ, Computable P0 ∧
      ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → holds p φ) →
        ∀ p : ℕ, p.Prime → P0 φ < p → holds p φ) ∧
    -- (4) Infinitely many primes p
    ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ holds p φ) := by
  let Ψ : ℕ → ℕ := fun φ => (transfer φ).1
  let P : ℕ → ℕ := fun φ => (transfer φ).2
  have hΨ_comp : Computable Ψ := Computable.fst.comp htransfer_comp
  have hP_comp : Computable P := Computable.snd.comp htransfer_comp
  -- (A) Explicit joint (p, φ) decision branching on P(φ) < p vs. p ≤ P(φ)
  have hjoint : ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ holds s.1 s.2) := by
    rcases ComputablePred.computable_iff.1 axFF.fpHolds_comp with ⟨fpB, hfpB, hfpEq⟩
    rcases ComputablePred.computable_iff.1 hloc with ⟨locB, hlocB, hlocEq⟩
    let branchB : ℕ × ℕ → Bool := fun s =>
      if P s.2 < s.1 then fpB (s.1, Ψ s.2) else locB s
    have hgt_comp : Computable (fun s : ℕ × ℕ => decide (P s.2 < s.1)) :=
      computable_decide_lt.comp (hP_comp.comp Computable.snd) Computable.fst
    have hfp_call : Computable (fun s : ℕ × ℕ => fpB (s.1, Ψ s.2)) :=
      hfpB.comp (Computable.fst.pair (hΨ_comp.comp Computable.snd))
    have hbranch_comp : Computable branchB := by
      have hcond : Computable (fun s : ℕ × ℕ =>
          cond (decide (P s.2 < s.1)) (fpB (s.1, Ψ s.2)) (locB s)) :=
        hgt_comp.cond hfp_call hlocB
      refine hcond.of_eq fun s => ?_
      simp [branchB]
    refine ComputablePred.computable_iff.2 ⟨branchB, hbranch_comp, ?_⟩
    funext s
    apply propext
    have hfp_iff : fpB (s.1, Ψ s.2) = true ↔ (s.1.Prime ∧ axFF.fpHolds s.1 (Ψ s.2)) := by
      have := congrFun hfpEq (s.1, Ψ s.2)
      simpa using this.symm
    have hloc_iff : locB s = true ↔ (s.1.Prime ∧ holds s.1 s.2) := by
      have := congrFun hlocEq s
      simpa using this.symm
    by_cases hgt : P s.2 < s.1
    · simp only [branchB, hgt, ↓reduceIte, hfp_iff]
      constructor
      · rintro ⟨hp, h⟩; exact ⟨hp, (htransfer_iff s.2 s.1 hp hgt).1 h⟩
      · rintro ⟨hp, h⟩; exact ⟨hp, (htransfer_iff s.2 s.1 hp hgt).2 h⟩
    · simp only [branchB, hgt, ↓reduceIte, hloc_iff]
  -- (B) Cofinite equivalence: holds for cofinitely many p ↔ Ψ(φ) holds for cofinitely many 𝔽_p
  have hcof_iff : ∀ φ : ℕ,
      (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → holds p φ) ↔
      (∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → axFF.fpHolds p (Ψ φ)) := by
    intro φ
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨max B (P φ), fun p hp hgt => ?_⟩
      have h1 : B < p := lt_of_le_of_lt (le_max_left B (P φ)) hgt
      have h2 : P φ < p := lt_of_le_of_lt (le_max_right B (P φ)) hgt
      exact (htransfer_iff φ p hp h2).1 (hB p hp h1)
    · rintro ⟨B, hB⟩
      refine ⟨max B (P φ), fun p hp hgt => ?_⟩
      have h1 : B < p := lt_of_le_of_lt (le_max_left B (P φ)) hgt
      have h2 : P φ < p := lt_of_le_of_lt (le_max_right B (P φ)) hgt
      exact (htransfer_iff φ p hp h2).2 (hB p hp h1)
  have hcof_comp :
      ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → holds p φ) :=
    (computablePred_comp axFF.cofiniteFp_comp hΨ_comp).of_eq fun φ => (hcof_iff φ).symm
  -- (C) Explicit Computable threshold P_0(φ) ≥ P(φ) via Computable.find (zero pre-assumed cutoff!)
  let Q : ℕ → ℕ → Prop := fun φ N =>
    (¬ ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → axFF.fpHolds p (Ψ φ)) ∨
    (P φ ≤ N ∧ ∀ p : ℕ, p.Prime → axFF.fpHolds p (axFF.disjSmallChar (Ψ φ) N))
  have hQ_comp : ComputablePred (fun s : ℕ × ℕ => Q s.1 s.2) := by
    have hnot_cof : ComputablePred
        (fun s : ℕ × ℕ => ¬ ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → axFF.fpHolds p (Ψ s.1)) :=
      (computablePred_comp axFF.cofiniteFp_comp (hΨ_comp.comp Computable.fst)).not
    have hle_comp : ComputablePred (fun s : ℕ × ℕ => P s.1 ≤ s.2) := by
      refine ComputablePred.computable_iff.2
        ⟨fun s => decide (P s.1 ≤ s.2),
          computable_decide_le.comp (hP_comp.comp Computable.fst) Computable.snd, ?_⟩
      funext s
      simp
    have hall_disj : ComputablePred
        (fun s : ℕ × ℕ => ∀ p : ℕ, p.Prime → axFF.fpHolds p (axFF.disjSmallChar (Ψ s.1) s.2)) :=
      computablePred_comp axFF.allFp_comp
        (axFF.disjSmallChar_comp.comp (hΨ_comp.comp Computable.fst) Computable.snd)
    exact computablePred_or hnot_cof (computablePred_and hle_comp hall_disj)
  have hQ_ex : ∀ φ : ℕ, ∃ N : ℕ, Q φ N := by
    intro φ
    by_cases hc : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → axFF.fpHolds p (Ψ φ)
    · rcases hc with ⟨B, hB⟩
      refine ⟨max (P φ) B, Or.inr ⟨le_max_left (P φ) B, ?_⟩⟩
      rw [axFF.allFp_disjSmallChar_iff]
      intro p hp hgt
      exact hB p hp (lt_of_le_of_lt (le_max_right (P φ) B) hgt)
    · exact ⟨0, Or.inl hc⟩
  have hP0_exists :
      ∃ P0 : ℕ → ℕ, Computable P0 ∧
        ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → holds p φ) →
          ∀ p : ℕ, p.Prime → P0 φ < p → holds p φ := by
    classical
    refine ⟨fun φ => Nat.find (hQ_ex φ), Computable.find hQ_comp hQ_ex, ?_⟩
    intro φ hcof p hp hgt
    have hcofFp : ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q → axFF.fpHolds q (Ψ φ) :=
      (hcof_iff φ).1 hcof
    have hspec : Q φ (Nat.find (hQ_ex φ)) := Nat.find_spec (hQ_ex φ)
    rcases hspec with hfalse | ⟨hPle, hall⟩
    · exact absurd hcofFp hfalse
    · have hfp : axFF.fpHolds p (Ψ φ) :=
        (axFF.allFp_disjSmallChar_iff (Ψ φ) (Nat.find (hQ_ex φ))).1 hall p hp hgt
      exact (htransfer_iff φ p hp (lt_of_le_of_lt hPle hgt)).2 hfp
  -- (D) All primes p: cofinite check ∧ bounded check for all primes p ≤ P_0(φ)
  have hall_comp : ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → holds p φ) := by
    rcases hP0_exists with ⟨P0, hP0_comp, hP0_sound⟩
    have hsmall_body : ComputablePred (fun s : ℕ × ℕ => s.2.Prime → holds s.2 s.1) := by
      have hnp : ComputablePred (fun s : ℕ × ℕ => ¬ s.2.Prime) :=
        (computablePred_comp computablePred_prime Computable.snd).not
      have hpos : ComputablePred (fun s : ℕ × ℕ => s.2.Prime ∧ holds s.2 s.1) :=
        computablePred_comp hjoint (Computable.snd.pair Computable.fst)
      refine (computablePred_or hnp hpos).of_eq fun s => ?_
      by_cases hp : s.2.Prime <;> simp [hp]
    have hbound : Computable (fun φ : ℕ => P0 φ + 1) :=
      Primrec.succ.to_comp.comp hP0_comp
    have hsmall : ComputablePred (fun φ : ℕ => ∀ p < P0 φ + 1, p.Prime → holds p φ) :=
      computablePred_bounded_forall hsmall_body hbound
    refine (computablePred_and hcof_comp hsmall).of_eq fun φ => ?_
    constructor
    · rintro ⟨hcof, hsm⟩ p hp
      by_cases hle : p ≤ P0 φ
      · exact hsm p (Nat.lt_succ_of_le hle) hp
      · exact hP0_sound φ hcof p hp (Nat.lt_of_not_ge hle)
    · intro hall
      exact ⟨⟨0, fun p hp _ => hall p hp⟩, fun p _ hp => hall p hp⟩
  -- (E) Infinitely many primes p: ¬ (neg φ holds for cofinitely many primes)
  have hinf_comp :
      ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ holds p φ) := by
    refine (computablePred_comp hcof_comp hneg_comp).not.of_eq fun φ => ?_
    constructor
    · intro hnot N
      by_contra hno
      apply hnot
      refine ⟨N, fun p hp hgt => ?_⟩
      have hnh : ¬ holds p φ := fun hh => hno ⟨p, hp, hgt, hh⟩
      exact (hholds_neg p φ hp).2 hnh
    · intro hinf ⟨B, hB⟩
      rcases hinf B with ⟨p, hp, hgt, hh⟩
      exact (hholds_neg p φ hp).1 (hB p hp hgt) hh
  exact ⟨hjoint, hall_comp, hcof_comp, hP0_exists, hinf_comp⟩

/-! ### Section 8 Assembly from `LargePrimeTransferSpec` -/

theorem thm5_2_from_transfer
    (axFF : AxFiniteFieldInterface)
    (spec : LargePrimeTransferSpec axFF)
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel)
    (hQpAgree : ∀ p φ, p.Prime → (spec.qpExpHolds p φ ↔ loc.qpExpHolds p φ))
    (hZpAgree : ∀ p φ, p.Prime → (spec.zpEpHolds p φ ↔ loc.zpEpHolds p φ)) :
    (ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ spec.qpExpHolds s.1 s.2) ∧
      ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ spec.zpEpHolds s.1 s.2)) ∧
    (ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → spec.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → spec.zpEpHolds p φ)) ∧
    (ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → spec.qpExpHolds p φ) ∧
      (∃ P0 : ℕ → ℕ, Computable P0 ∧
        ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → spec.qpExpHolds p φ) →
          ∀ p : ℕ, p.Prime → P0 φ < p → spec.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → spec.zpEpHolds p φ) ∧
      (∃ P0 : ℕ → ℕ, Computable P0 ∧
        ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → spec.zpEpHolds p φ) →
          ∀ p : ℕ, p.Prime → P0 φ < p → spec.zpEpHolds p φ)) ∧
    (ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ spec.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ spec.zpEpHolds p φ)) := by
  have hthm1 := target8_thm1_local_padic_decidability tower schanuel loc
  have hlocQp : ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ spec.qpExpHolds s.1 s.2) := by
    refine hthm1.2.2.1.of_eq fun s => ?_
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, (hQpAgree s.1 s.2 hp).2 h⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, (hQpAgree s.1 s.2 hp).1 h⟩
  have hlocZp : ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ spec.zpEpHolds s.1 s.2) := by
    refine hthm1.2.2.2.1.of_eq fun s => ?_
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, (hZpAgree s.1 s.2 hp).2 h⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, (hZpAgree s.1 s.2 hp).1 h⟩
  rcases uniform_all_primes_of_transfer axFF spec.qpExpHolds spec.expNeg spec.expNeg_comp
    spec.qpExpHolds_neg spec.transferQp spec.transferQp_comp spec.transferQp_iff hlocQp with
    ⟨hQpJoint, hQpAll, hQpCof, hQpP0, hQpInf⟩
  rcases uniform_all_primes_of_transfer axFF spec.zpEpHolds spec.zpNeg spec.zpNeg_comp
    spec.zpEpHolds_neg spec.transferZp spec.transferZp_comp spec.transferZp_iff hlocZp with
    ⟨hZpJoint, hZpAll, hZpCof, hZpP0, hZpInf⟩
  exact ⟨⟨hQpJoint, hZpJoint⟩, ⟨hQpAll, hZpAll⟩, ⟨hQpCof, hQpP0, hZpCof, hZpP0⟩, ⟨hQpInf, hZpInf⟩⟩

/-! ### Joint `Nonempty` Consistency Witnesses for Combined Local & Uniform Hypotheses -/

theorem computablePred_even_nat : ComputablePred (fun φ : ℕ => φ % 2 = 0) := by
  have hcomp : Computable (fun φ : ℕ => decide (φ % 2 = 0)) :=
    computable_decide_eq_nat.comp
      (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2)) (Computable.const 0)
  refine ComputablePred.computable_iff.2 ⟨fun φ => decide (φ % 2 = 0), hcomp, ?_⟩
  funext φ
  simp

/-- Joint `Nonempty` consistency witness for the combined tuple
`(axFF, spec, tower, schanuel, loc, cp)` together with `hQpAgree` and `hZpAgree`
(proving the combined theorem hypotheses are simultaneously satisfiable and non-vacuous). -/
theorem local_uniform_joint_nonempty_witness (p : ℕ) (hp : p.Prime) :
    Nonempty (Σ' (axFF : AxFiniteFieldInterface)
      (spec : LargePrimeTransferSpec axFF)
      (tower : KrasnerTowerData)
      (schanuel : PadicSchanuelInterface)
      (loc : LocalPadicDecisionSystem tower schanuel)
      (_cp : CpFullDiskSystem tower schanuel loc p),
      (∀ q φ, q.Prime → (spec.qpExpHolds q φ ↔ loc.qpExpHolds q φ)) ∧
      (∀ q φ, q.Prime → (spec.zpEpHolds q φ ↔ loc.zpEpHolds q φ))) := by
  have heven := computablePred_even_nat
  have hmod2_neg : ∀ φ : ℕ, (φ + 1) % 2 = 0 ↔ ¬ φ % 2 = 0 := fun φ => by omega
  let axFF : AxFiniteFieldInterface := {
    fpHolds := fun _ Ψ => Ψ % 2 = 0
    fpHolds_comp := computablePred_and
      (computablePred_comp computablePred_prime Computable.fst)
      (computablePred_comp heven Computable.snd)
    ringNeg := fun Ψ => Ψ + 1
    ringNeg_comp := Primrec.succ.to_comp
    fpHolds_neg := fun _ Ψ _ => hmod2_neg Ψ
    cofiniteFp_comp := heven.of_eq fun Ψ => by
      constructor
      · intro h; exact ⟨0, fun _ _ _ => h⟩
      · rintro ⟨P0, hP0⟩
        rcases Nat.exists_infinite_primes (P0 + 1) with ⟨q, hqge, hqprime⟩
        exact hP0 q hqprime (by omega)
    allFp_comp := heven.of_eq fun Ψ => by
      constructor
      · intro h _ _; exact h
      · intro h; exact h 2 Nat.prime_two
    disjSmallChar := fun Ψ _ => Ψ
    disjSmallChar_comp := Computable.fst
    allFp_disjSmallChar_iff := fun Ψ N => by
      constructor
      · intro h q hq _; exact h q hq
      · intro h q _
        rcases Nat.exists_infinite_primes (N + 1) with ⟨r, hrge, hrprime⟩
        exact h r hrprime (by omega)
    allChar0Pseudofinite := fun Ψ => Ψ % 2 = 0
    ax_thm8_pseudofinite := fun Ψ => by
      constructor
      · intro h; exact ⟨0, fun _ _ _ => h⟩
      · rintro ⟨P0, hP0⟩
        rcases Nat.exists_infinite_primes (P0 + 1) with ⟨q, hqge, hqprime⟩
        exact hP0 q hqprime (by omega)
  }
  let spec : LargePrimeTransferSpec axFF := {
    qpExpHolds := fun _ φ => φ % 2 = 0
    zpEpHolds := fun _ φ => φ % 2 = 0
    expNeg := fun φ => φ + 1
    expNeg_comp := Primrec.succ.to_comp
    qpExpHolds_neg := fun _ φ _ => hmod2_neg φ
    zpNeg := fun φ => φ + 1
    zpNeg_comp := Primrec.succ.to_comp
    zpEpHolds_neg := fun _ φ _ => hmod2_neg φ
    transferQp := fun φ => (φ, 2)
    transferQp_comp := Computable.id.pair (Computable.const 2)
    transferQp_ge := fun _ => le_rfl
    transferQp_iff := fun _ _ _ _ => Iff.rfl
    transferZp := fun φ => (φ, 2)
    transferZp_comp := Computable.id.pair (Computable.const 2)
    transferZp_ge := fun _ => le_rfl
    transferZp_iff := fun _ _ _ _ => Iff.rfl
  }
  let tower : KrasnerTowerData := {
    polyQCode := fun _ _ => 0
    polyHCode := fun _ _ => 0
    polyQCode_comp := Computable.const 0
    polyHCode_comp := Computable.const 0
    localDeg := fun _ _ => 1
    globalDeg := fun _ _ => 1
    localDeg_comp := Computable.const 1
    globalDeg_comp := Computable.const 1
    localDeg_pos := fun _ _ _ _ => le_rfl
    local_le_global := fun _ _ _ _ => le_rfl
    galoisOrder := fun _ _ => 1
    galoisOrder_eq_localDeg := fun _ _ _ _ => rfl
    actionMat := fun _ _ _ => 1
    actionMat_det_unit := fun _ _ _ _ _ => by simp
  }
  let schanuel : PadicSchanuelInterface := {
    Cp := fun _ => PUnit
    zeroCp := fun _ => PUnit.unit
    val := fun _ _ => 0
    expP := fun _ _ => PUnit.unit
    qLinDim := fun _ => 0
    trdegExp := fun _ => 0
    padic_schanuel := fun _ _ _ _ _ => le_rfl
  }
  let loc : LocalPadicDecisionSystem tower schanuel := {
    zpecHolds := fun _ φ => φ % 2 = 0
    qpExpLogHolds := fun _ φ => φ % 2 = 0
    qpExpHolds := fun _ φ => φ % 2 = 0
    zpEpHolds := fun _ φ => φ % 2 = 0
    zpecNeg := fun φ => φ + 1
    zpecNeg_comp := Primrec.succ.to_comp
    zpecHolds_neg := fun _ φ _ => hmod2_neg φ
    toExistential := fun _ φ => φ
    toExistential_comp := Computable.snd
    isExistential := fun _ => True
    toExistential_isEx := fun _ _ _ => trivial
    toExistential_iff := fun _ _ _ => Iff.rfl
    exCertCheck := fun _ φ _ => decide (φ % 2 = 0)
    exCertCheck_comp :=
      (computable_decide_eq_nat.comp
        (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2)) (Computable.const 0)).comp
        (Computable.fst.comp Computable.snd)
    exCertCheck_sound := fun _ φ _ _ _ h => of_decide_eq_true h
    exCertCheck_complete := fun _ _ _ φ _ _ h => ⟨0, decide_eq_true h⟩
    interpQpExpLog := fun _ φ => φ
    interpQpExpLog_comp := Computable.snd
    interpQpExpLog_iff := fun _ _ _ => Iff.rfl
    interpQpExp := fun _ φ => φ
    interpQpExp_comp := Computable.snd
    interpQpExp_iff := fun _ _ _ => Iff.rfl
    interpZpEp := fun _ φ => φ
    interpZpEp_comp := Computable.snd
    interpZpEp_iff := fun _ _ _ => Iff.rfl
    FinExt := fun _ => PUnit
    finExtExpLogHolds := fun _ φ => φ % 2 = 0
    interpFinExt := fun _ φ => φ
    interpFinExt_comp := fun _ => Computable.id
    interpFinExt_iff := fun _ _ _ => Iff.rfl
  }
  let cp : CpFullDiskSystem tower schanuel loc p := {
    hp := hp
    ocpExpHolds := fun φ => φ % 2 = 0
    cpOpenDiskHolds := fun φ => φ % 2 = 0
    cpClosedSubdiskHolds := fun _ _ φ => φ % 2 = 0
    EnvOcp := PUnit
    EnvCp := PUnit
    ocpFormulaHolds := fun φ _ => φ % 2 = 0
    cpOpenFormulaHolds := fun φ _ => φ % 2 = 0
    cpClosedFormulaHolds := fun _ _ φ _ => φ % 2 = 0
    oknExpHolds := fun _ ψ => ψ % 2 = 0
    interpOknToZpec := fun _ ψ => ψ
    interpOknToZpec_comp := Computable.snd
    interpOknToZpec_iff := fun _ _ _ => Iff.rfl
    ocpNeg := fun φ => φ + 1
    ocpNeg_comp := Primrec.succ.to_comp
    ocpHolds_neg := hmod2_neg
    ocpToEx := fun φ => φ
    ocpToEx_comp := Computable.id
    isOcpEx := fun _ => True
    ocpToEx_isEx := fun _ => trivial
    ocpToEx_iff := fun _ => Iff.rfl
    ocpFormulaToEx := fun φ => φ
    ocpFormulaToEx_comp := Computable.id
    isOcpExFormula := fun _ => True
    ocpFormulaToEx_isEx := fun _ => trivial
    ocpFormulaToEx_iff := fun _ _ => Iff.rfl
    mar13_prop641 := fun _ _ => ⟨fun h => ⟨1, le_rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    transOpenToOcp := fun φ => φ
    transOpenToOcp_comp := Computable.id
    transOpenToOcp_iff := fun _ => Iff.rfl
    transOpenFormulaToOcp := fun φ => φ
    transOpenFormulaToOcp_comp := Computable.id
    transOcpExFormulaToOpenEx := fun ψ => ψ
    transOcpExFormulaToOpenEx_comp := Computable.id
    isCpOpenExFormula := fun _ => True
    transOcpExFormulaToOpenEx_isEx := fun _ _ => trivial
    liftEnvOpen := fun _ => PUnit.unit
    transOpenFormulaToOcp_iff := fun _ _ => Iff.rfl
    transOcpExFormulaToOpenEx_iff := fun _ _ _ => Iff.rfl
    transClosedToOcp := fun _ _ φ => φ
    transClosedToOcp_comp := fun _ _ => Computable.id
    transClosedToOcp_iff := fun _ _ _ => Iff.rfl
    transClosedFormulaToOcp := fun _ _ φ => φ
    transClosedFormulaToOcp_comp := fun _ _ => Computable.id
    transOcpExFormulaToClosedEx := fun _ _ ψ => ψ
    transOcpExFormulaToClosedEx_comp := fun _ _ => Computable.id
    isCpClosedExFormula := fun _ _ _ => True
    transOcpExFormulaToClosedEx_isEx := fun _ _ _ _ => trivial
    liftEnvClosed := fun _ _ _ => PUnit.unit
    transClosedFormulaToOcp_iff := fun _ _ _ _ => Iff.rfl
    transOcpExFormulaToClosedEx_iff := fun _ _ _ _ _ => Iff.rfl
  }
  exact ⟨⟨axFF, spec, tower, schanuel, loc, cp, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩⟩

/-- **Target 10 (`Theorem5_UniformAllPrimes`, Theorem 5(2) — Wiring `[OAI382]`-Free Thm 5(1) + `[Ax68]` + Thm 1):**
Instantiates `thm5_2_from_transfer` directly with `toLargePrimeTransferSpec axFF asym` from
`Theorem4_5LargePrime`. -/
theorem target10_thm5_uniform_all_primes_decidability
    (axFF : AxFiniteFieldInterface)
    (asym : AsymptoticExpAKESystem axFF)
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel)
    (hQpAgree : ∀ p φ, p.Prime → (asym.qpExpHolds p φ ↔ loc.qpExpHolds p φ))
    (hZpAgree : ∀ p φ, p.Prime → (asym.zpEpHolds p φ ↔ loc.zpEpHolds p φ)) :
    (ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ asym.qpExpHolds s.1 s.2) ∧
      ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ asym.zpEpHolds s.1 s.2)) ∧
    (ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → asym.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∀ p : ℕ, p.Prime → asym.zpEpHolds p φ)) ∧
    (ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.qpExpHolds p φ) ∧
      (∃ P0 : ℕ → ℕ, Computable P0 ∧
        ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → asym.qpExpHolds p φ) →
          ∀ p : ℕ, p.Prime → P0 φ < p → asym.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∃ P0 : ℕ, ∀ p : ℕ, p.Prime → P0 < p → asym.zpEpHolds p φ) ∧
      (∃ P0 : ℕ → ℕ, Computable P0 ∧
        ∀ φ : ℕ, (∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → asym.zpEpHolds p φ) →
          ∀ p : ℕ, p.Prime → P0 φ < p → asym.zpEpHolds p φ)) ∧
    (ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ asym.qpExpHolds p φ) ∧
      ComputablePred (fun φ : ℕ => ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ asym.zpEpHolds p φ)) :=
  thm5_2_from_transfer axFF (toLargePrimeTransferSpec axFF asym) tower schanuel loc hQpAgree hZpAgree

end ExponentialAKE
