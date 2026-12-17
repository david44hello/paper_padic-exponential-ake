/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import ExponentialAKE.Core

/-!
# Section 3: Local `p`-Adic Decidability Reductions (Theorem 1)

This module proves the genuine Mathlib computability reductions (`Computable`, `ComputablePred`,
`REPred`, `Partrec.rfind`, and Post's theorem `ComputablePred.computable_iff_re_compl_re'`) for
Theorem 1 of *One Algorithm Decides p-Adic Exponential Fields Across All Primes* on the supplied
interfaces `KrasnerTowerData`, `PadicSchanuelInterface`, and `LocalPadicDecisionSystem`:
1. Self-contained reusable genuine-computability combinators (including `computablePred_prime`,
   boolean closures, pullback along computable maps, `rePred_exists_bool`, and bounded universal
   quantification `computablePred_bounded_forall`);
2. Joint `(p, φ)` `ComputablePred` for `loc.zpecHolds`, proved via Post's theorem from the
   supplied existential certificate verifier (consuming `tower` and `schanuel.padic_schanuel`)
   and uniform existential translation;
3. Joint `(p, φ)` `ComputablePred` for `loc.qpExpLogHolds`, `loc.qpExpHolds`, and `loc.zpEpHolds`
   (`c_2 = 4`), deduced via the supplied uniform computable interpretations;
4. Fixed finite-extension `ComputablePred` for `loc.finExtExpLogHolds K` on every prime `p` and
   `K : loc.FinExt p`.
-/

@[expose] public section

namespace ExponentialAKE

/-! ### Reusable Genuine-Computability Combinators (`Mathlib.Computability.RE`) -/

/-- Bounded divisor checker `hasDivisorLe n k`: true iff there exists `d` with `2 ≤ d ≤ k` and `d ∣ n`. -/
def hasDivisorLe (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => hasDivisorLe n k || (decide (2 ≤ k + 1) && decide (n % (k + 1) = 0))

theorem hasDivisorLe_iff (n : ℕ) :
    ∀ k : ℕ, hasDivisorLe n k = true ↔ ∃ d : ℕ, 2 ≤ d ∧ d ≤ k ∧ d ∣ n := by
  intro k
  induction k with
  | zero =>
    simp [hasDivisorLe]
  | succ m ih =>
    simp only [hasDivisorLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih,
      Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro (⟨d, hd2, hdm, hdvd⟩ | ⟨hm2, hmod⟩)
      · exact ⟨d, hd2, Nat.le_succ_of_le hdm, hdvd⟩
      · exact ⟨m + 1, hm2, le_rfl, hmod⟩
    · rintro ⟨d, hd2, hdm, hdvd⟩
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact Or.inr ⟨hd2, hdvd⟩
      · exact Or.inl ⟨d, hd2, Nat.lt_succ_iff.1 hlt, hdvd⟩

theorem computable_decide_le : Computable₂ (fun a b : ℕ => decide (a ≤ b)) :=
  Primrec.nat_le.computablePred.decide

theorem computable_decide_lt : Computable₂ (fun a b : ℕ => decide (a < b)) :=
  Primrec.nat_lt.computablePred.decide

theorem computable_decide_eq_nat : Computable₂ (fun a b : ℕ => decide (a = b)) :=
  (Primrec.eq : PrimrecRel ((· = ·) : ℕ → ℕ → Prop)).computablePred.decide

theorem computable_hasDivisorLe : Computable₂ hasDivisorLe := by
  have hstep : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) =>
      q.2.2 || (decide (2 ≤ q.2.1 + 1) && decide (q.1.1 % (q.2.1 + 1) = 0))) := by
    have hq11 : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) => q.1.1) :=
      Computable.fst.comp Computable.fst
    have hq21 : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hsucc : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) => q.2.1 + 1) :=
      Primrec.succ.to_comp.comp hq21
    have hge2 : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) => decide (2 ≤ q.2.1 + 1)) :=
      computable_decide_le.comp (Computable.const 2) hsucc
    have hmod : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) => q.1.1 % (q.2.1 + 1)) :=
      Primrec.nat_mod.to_comp.comp hq11 hsucc
    have hmod0 : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) => decide (q.1.1 % (q.2.1 + 1) = 0)) :=
      computable_decide_eq_nat.comp hmod (Computable.const 0)
    have hih : Computable (fun q : (ℕ × ℕ) × (ℕ × Bool) => q.2.2) :=
      Computable.snd.comp Computable.snd
    exact Primrec.or.to_comp.comp hih (Primrec.and.to_comp.comp hge2 hmod0)
  have hrec := Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ : ℕ × ℕ => false)
    (h := fun (p : ℕ × ℕ) (ih : ℕ × Bool) =>
      ih.2 || (decide (2 ≤ ih.1 + 1) && decide (p.1 % (ih.1 + 1) = 0)))
    Computable.snd (Computable.const false) hstep
  refine hrec.of_eq fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih =>
    simpa [hasDivisorLe] using
      congrArg (fun b => b || (decide (2 ≤ k + 1) && decide (p.1 % (k + 1) = 0))) ih

theorem computablePred_prime : ComputablePred Nat.Prime := by
  have hcomp : Computable (fun n : ℕ => decide (2 ≤ n) && !hasDivisorLe n (n - 1)) := by
    have hge2 : Computable (fun n : ℕ => decide (2 ≤ n)) :=
      computable_decide_le.comp (Computable.const 2) Computable.id
    have hsub : Computable (fun n : ℕ => n - 1) :=
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp
    have hdiv : Computable (fun n : ℕ => hasDivisorLe n (n - 1)) :=
      computable_hasDivisorLe.comp Computable.id hsub
    exact Primrec.and.to_comp.comp hge2 (Primrec.not.to_comp.comp hdiv)
  refine ComputablePred.computable_iff.2
    ⟨fun n => decide (2 ≤ n) && !hasDivisorLe n (n - 1), hcomp, ?_⟩
  funext n
  apply propext
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro hdiv
    rcases (hasDivisorLe_iff n (n - 1)).1 hdiv with ⟨d, hd2, hdle, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  · rintro ⟨hn2, hnodiv⟩
    rw [Nat.prime_def_lt]
    refine ⟨hn2, fun d hdlt hdvd => ?_⟩
    by_contra hd1
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd
      omega
    have hd2 : 2 ≤ d := by omega
    have hdle : d ≤ n - 1 := by omega
    exact hnodiv ((hasDivisorLe_iff n (n - 1)).2 ⟨d, hd2, hdle, hdvd⟩)

theorem computablePred_comp {α β : Type} [Primcodable α] [Primcodable β]
    {q : β → Prop} {f : α → β} (hq : ComputablePred q) (hf : Computable f) :
    ComputablePred (fun a => q (f a)) := by
  rcases ComputablePred.computable_iff.1 hq with ⟨g, hg, hqeq⟩
  refine ComputablePred.computable_iff.2 ⟨fun a => g (f a), hg.comp hf, ?_⟩
  funext a
  exact congrFun hqeq (f a)

theorem computablePred_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  rcases ComputablePred.computable_iff.1 hp with ⟨fp, hfp, hpeq⟩
  rcases ComputablePred.computable_iff.1 hq with ⟨fq, hfq, hqeq⟩
  refine ComputablePred.computable_iff.2 ⟨fun a => fp a && fq a,
    Primrec.and.to_comp.comp hfp hfq, ?_⟩
  funext a
  have h1 := congrFun hpeq a
  have h2 := congrFun hqeq a
  apply propext
  simp only [Bool.and_eq_true, ← h1, ← h2]

theorem computablePred_or {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∨ q a) := by
  rcases ComputablePred.computable_iff.1 hp with ⟨fp, hfp, hpeq⟩
  rcases ComputablePred.computable_iff.1 hq with ⟨fq, hfq, hqeq⟩
  refine ComputablePred.computable_iff.2 ⟨fun a => fp a || fq a,
    Primrec.or.to_comp.comp hfp hfq, ?_⟩
  funext a
  have h1 := congrFun hpeq a
  have h2 := congrFun hqeq a
  apply propext
  simp only [Bool.or_eq_true, ← h1, ← h2]

theorem rePred_exists_bool {α : Type} [Primcodable α] {b : α → ℕ → Bool}
    (hb : Computable (fun s : α × ℕ => b s.1 s.2)) :
    REPred (fun a => ∃ n : ℕ, b a n = true) := by
  have hr : Partrec (fun a : α => Nat.rfind (fun n => Part.some (b a n))) :=
    Partrec.rfind hb.partrec
  refine hr.dom_re.of_eq fun a => ?_
  let f : ℕ →. Bool := fun k => Part.some (b a k)
  change (Nat.rfind f).Dom ↔ ∃ n : ℕ, b a n = true
  constructor
  · intro hdom
    rcases Part.dom_iff_mem.1 hdom with ⟨m, hm⟩
    have htrue : true ∈ f m := (Nat.mem_rfind.1 hm).1
    exact ⟨m, (Part.mem_some_iff.1 htrue).symm⟩
  · rintro ⟨n, hn⟩
    classical
    let m : ℕ := Nat.find (⟨n, hn⟩ : ∃ k, b a k = true)
    have hm_true : b a m = true := Nat.find_spec (⟨n, hn⟩ : ∃ k, b a k = true)
    have hm_min : ∀ k < m, b a k = false := by
      intro k hk
      have hnt : b a k ≠ true := Nat.find_min (⟨n, hn⟩ : ∃ k, b a k = true) hk
      cases hbk : b a k
      · rfl
      · exact absurd hbk hnt
    have hmem : m ∈ Nat.rfind f :=
      Nat.mem_rfind.2 ⟨Part.mem_some_iff.2 hm_true.symm, fun {k} hk =>
        Part.mem_some_iff.2 (hm_min k hk).symm⟩
    exact Part.dom_iff_mem.2 ⟨m, hmem⟩

/-- Bounded universal quantifier over `n < k` preserves genuine `ComputablePred`. -/
def boundedAllBool {α : Type} (g : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => true
  | k + 1 => boundedAllBool g a k && g a k

theorem boundedAllBool_iff {α : Type} (g : α → ℕ → Bool) (a : α) :
    ∀ k : ℕ, boundedAllBool g a k = true ↔ ∀ n < k, g a n = true := by
  intro k
  induction k with
  | zero =>
    simp [boundedAllBool]
  | succ m ih =>
    simp only [boundedAllBool, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hall, hm⟩ n hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
      · exact hall n hlt
      · exact hm
    · intro h
      exact ⟨fun n hn => h n (Nat.lt_succ_of_lt hn), h m (Nat.lt_succ_self m)⟩

theorem computable_boundedAllBool {α : Type} [Primcodable α] {g : α → ℕ → Bool}
    (hg : Computable (fun s : α × ℕ => g s.1 s.2)) :
    Computable (fun s : α × ℕ => boundedAllBool g s.1 s.2) := by
  have hstep : Computable (fun q : (α × ℕ) × (ℕ × Bool) => q.2.2 && g q.1.1 q.2.1) := by
    have hih : Computable (fun q : (α × ℕ) × (ℕ × Bool) => q.2.2) :=
      Computable.snd.comp Computable.snd
    have hq11 : Computable (fun q : (α × ℕ) × (ℕ × Bool) => q.1.1) :=
      Computable.fst.comp Computable.fst
    have hq21 : Computable (fun q : (α × ℕ) × (ℕ × Bool) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hg_call : Computable (fun q : (α × ℕ) × (ℕ × Bool) => g q.1.1 q.2.1) :=
      hg.comp (hq11.pair hq21)
    exact Primrec.and.to_comp.comp hih hg_call
  have hrec := Computable.nat_rec (f := fun s : α × ℕ => s.2) (g := fun _ : α × ℕ => true)
    (h := fun (s : α × ℕ) (ih : ℕ × Bool) => ih.2 && g s.1 ih.1)
    Computable.snd (Computable.const true) hstep
  refine hrec.of_eq fun s => ?_
  induction s.2 with
  | zero => rfl
  | succ k ih =>
    simpa [boundedAllBool] using congrArg (fun b => b && g s.1 k) ih

theorem computablePred_bounded_forall {α : Type} [Primcodable α]
    {P : α → ℕ → Prop} {bound : α → ℕ}
    (hP : ComputablePred (fun s : α × ℕ => P s.1 s.2))
    (hbound : Computable bound) :
    ComputablePred (fun a => ∀ n < bound a, P a n) := by
  rcases ComputablePred.computable_iff.1 hP with ⟨g, hg, hPeq⟩
  have hcomp : Computable (fun a : α => boundedAllBool (fun x n => g (x, n)) a (bound a)) :=
    (computable_boundedAllBool (g := fun x n => g (x, n)) hg).comp (Computable.id.pair hbound)
  refine ComputablePred.computable_iff.2 ⟨fun a => boundedAllBool (fun x n => g (x, n)) a (bound a),
    hcomp, ?_⟩
  funext a
  apply propext
  rw [boundedAllBool_iff]
  constructor
  · intro h n hn
    have heq := congrFun hPeq (a, n)
    exact heq.symm ▸ h n hn
  · intro h n hn
    have heq := congrFun hPeq (a, n)
    exact heq ▸ h n hn

/-! ### Theorem 1: Joint `(p, φ)` Decidability of `ℤ_{p,EC}`, `ℚ_p`, `ℤ_p`, and All Finite Extensions `K / ℚ_p` -/

theorem zpec_joint_computable
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel) :
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.zpecHolds s.1 s.2) := by
  have htower_ok :
      ∀ p n, p.Prime → 1 ≤ n →
        tower.localDeg p n ≤ tower.globalDeg p n ∧
        ∀ σ : Fin (tower.galoisOrder p n), IsUnit (tower.actionMat p n σ).det :=
    fun p n hp hn => ⟨tower.local_le_global p n hp hn, fun σ => tower.actionMat_det_unit p n σ hp hn⟩
  rcases ComputablePred.computable_iff.1 computablePred_prime with ⟨primeB, hprimeB, hprimeEq⟩
  have hprime_iff : ∀ p : ℕ, primeB p = true ↔ p.Prime := fun p => by
    have := congrFun hprimeEq p
    simpa using this.symm
  -- Positive semi-decision (REPred) via existential certificate verifier
  have hRE_pos : REPred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.zpecHolds s.1 s.2) := by
    have hq11 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1) :=
      Computable.fst.comp Computable.fst
    have hq12 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) :=
      Computable.snd.comp Computable.fst
    have hq2 : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Computable.snd
    have hp1 : Computable (fun q : (ℕ × ℕ) × ℕ => primeB q.1.1) :=
      hprimeB.comp hq11
    have htoEx : Computable (fun q : (ℕ × ℕ) × ℕ => loc.toExistential q.1.1 q.1.2) :=
      loc.toExistential_comp.comp hq11 hq12
    have harg : Computable (fun q : (ℕ × ℕ) × ℕ =>
        (q.1.1, loc.toExistential q.1.1 q.1.2, q.2)) :=
      hq11.pair (htoEx.pair hq2)
    have hchk : Computable (fun q : (ℕ × ℕ) × ℕ =>
        loc.exCertCheck q.1.1 (loc.toExistential q.1.1 q.1.2) q.2) :=
      @Computable.comp ((ℕ × ℕ) × ℕ) (ℕ × ℕ × ℕ) Bool _ _ _
        (fun t : ℕ × ℕ × ℕ => loc.exCertCheck t.1 t.2.1 t.2.2)
        (fun q : (ℕ × ℕ) × ℕ => (q.1.1, loc.toExistential q.1.1 q.1.2, q.2))
        loc.exCertCheck_comp harg
    have hposB : Computable (fun q : (ℕ × ℕ) × ℕ =>
        primeB q.1.1 && loc.exCertCheck q.1.1 (loc.toExistential q.1.1 q.1.2) q.2) :=
      Primrec.and.to_comp.comp hp1 hchk
    refine (rePred_exists_bool (b := fun s c =>
      primeB s.1 && loc.exCertCheck s.1 (loc.toExistential s.1 s.2) c) hposB).of_eq fun s => ?_
    simp only [Bool.and_eq_true, hprime_iff]
    constructor
    · rintro ⟨c, hp, hchk_t⟩
      refine ⟨hp, (loc.toExistential_iff s.1 s.2 hp).2 ?_⟩
      exact loc.exCertCheck_sound s.1 (loc.toExistential s.1 s.2) c hp
        (loc.toExistential_isEx s.1 s.2 hp) hchk_t
    · rintro ⟨hp, hholds⟩
      have hEx : loc.zpecHolds s.1 (loc.toExistential s.1 s.2) :=
        (loc.toExistential_iff s.1 s.2 hp).1 hholds
      rcases loc.exCertCheck_complete htower_ok schanuel.padic_schanuel s.1
        (loc.toExistential s.1 s.2) hp (loc.toExistential_isEx s.1 s.2 hp) hEx with ⟨c, hc⟩
      exact ⟨c, hp, hc⟩
  -- Negative semi-decision (REPred for complement) via ¬ prime ∨ existential certificate for ¬ φ
  have hRE_neg : REPred (fun s : ℕ × ℕ => ¬ (s.1.Prime ∧ loc.zpecHolds s.1 s.2)) := by
    have hq11 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1) :=
      Computable.fst.comp Computable.fst
    have hq12 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) :=
      Computable.snd.comp Computable.fst
    have hq2 : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Computable.snd
    have hnp1 : Computable (fun q : (ℕ × ℕ) × ℕ => !primeB q.1.1) :=
      Primrec.not.to_comp.comp (hprimeB.comp hq11)
    have hnegPhi : Computable (fun q : (ℕ × ℕ) × ℕ => loc.zpecNeg q.1.2) :=
      loc.zpecNeg_comp.comp hq12
    have htoEx : Computable (fun q : (ℕ × ℕ) × ℕ =>
        loc.toExistential q.1.1 (loc.zpecNeg q.1.2)) :=
      loc.toExistential_comp.comp hq11 hnegPhi
    have harg : Computable (fun q : (ℕ × ℕ) × ℕ =>
        (q.1.1, loc.toExistential q.1.1 (loc.zpecNeg q.1.2), q.2)) :=
      hq11.pair (htoEx.pair hq2)
    have hchk : Computable (fun q : (ℕ × ℕ) × ℕ =>
        loc.exCertCheck q.1.1 (loc.toExistential q.1.1 (loc.zpecNeg q.1.2)) q.2) :=
      @Computable.comp ((ℕ × ℕ) × ℕ) (ℕ × ℕ × ℕ) Bool _ _ _
        (fun t : ℕ × ℕ × ℕ => loc.exCertCheck t.1 t.2.1 t.2.2)
        (fun q : (ℕ × ℕ) × ℕ => (q.1.1, loc.toExistential q.1.1 (loc.zpecNeg q.1.2), q.2))
        loc.exCertCheck_comp harg
    have hnegB : Computable (fun q : (ℕ × ℕ) × ℕ =>
        (!primeB q.1.1) || loc.exCertCheck q.1.1 (loc.toExistential q.1.1 (loc.zpecNeg q.1.2)) q.2) :=
      Primrec.or.to_comp.comp hnp1 hchk
    refine (rePred_exists_bool (b := fun s c =>
      (!primeB s.1) || loc.exCertCheck s.1 (loc.toExistential s.1 (loc.zpecNeg s.2)) c) hnegB).of_eq
      fun s => ?_
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · rintro ⟨c, hnp | hchk_t⟩
      · intro ⟨hp, _⟩
        exact hnp ((hprime_iff s.1).2 hp)
      · intro ⟨hp, hholds⟩
        have hEx := loc.exCertCheck_sound s.1 (loc.toExistential s.1 (loc.zpecNeg s.2)) c hp
          (loc.toExistential_isEx s.1 (loc.zpecNeg s.2) hp) hchk_t
        have hneg := (loc.toExistential_iff s.1 (loc.zpecNeg s.2) hp).2 hEx
        exact (loc.zpecHolds_neg s.1 s.2 hp).1 hneg hholds
    · intro hnot
      by_cases hp : s.1.Prime
      · have hnholds : ¬ loc.zpecHolds s.1 s.2 := fun h => hnot ⟨hp, h⟩
        have hneg : loc.zpecHolds s.1 (loc.zpecNeg s.2) :=
          (loc.zpecHolds_neg s.1 s.2 hp).2 hnholds
        have hEx : loc.zpecHolds s.1 (loc.toExistential s.1 (loc.zpecNeg s.2)) :=
          (loc.toExistential_iff s.1 (loc.zpecNeg s.2) hp).1 hneg
        rcases loc.exCertCheck_complete htower_ok schanuel.padic_schanuel s.1
          (loc.toExistential s.1 (loc.zpecNeg s.2)) hp
          (loc.toExistential_isEx s.1 (loc.zpecNeg s.2) hp) hEx with ⟨c, hc⟩
        exact ⟨c, Or.inr hc⟩
      · exact ⟨0, Or.inl (mt (hprime_iff s.1).1 hp)⟩
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨hRE_pos, hRE_neg⟩

/-! ### Top-Level Section 3 Theorem (Theorem 1) -/

/-- **Section 3 (`Theorem1_LocalPadic`, Theorem 1 — Uses `[OAI382]`).** -/
theorem target8_thm1_local_padic_decidability
    (tower : KrasnerTowerData)
    (schanuel : PadicSchanuelInterface)
    (loc : LocalPadicDecisionSystem tower schanuel) :
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.zpecHolds s.1 s.2) ∧
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.qpExpLogHolds s.1 s.2) ∧
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.qpExpHolds s.1 s.2) ∧
    ComputablePred (fun s : ℕ × ℕ => s.1.Prime ∧ loc.zpEpHolds s.1 s.2) ∧
    (∀ (p : ℕ), p.Prime → ∀ (K : loc.FinExt p),
      ComputablePred (fun φ : ℕ => loc.finExtExpLogHolds K φ)) := by
  have hzpec := zpec_joint_computable tower schanuel loc
  refine ⟨hzpec, ?_, ?_, ?_, ?_⟩
  · have hmap : Computable (fun s : ℕ × ℕ => (s.1, loc.interpQpExpLog s.1 s.2)) :=
      Computable.fst.pair (loc.interpQpExpLog_comp.comp Computable.fst Computable.snd)
    refine (computablePred_comp hzpec hmap).of_eq fun s => ?_
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, (loc.interpQpExpLog_iff s.1 s.2 hp).2 h⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, (loc.interpQpExpLog_iff s.1 s.2 hp).1 h⟩
  · have hmap : Computable (fun s : ℕ × ℕ => (s.1, loc.interpQpExp s.1 s.2)) :=
      Computable.fst.pair (loc.interpQpExp_comp.comp Computable.fst Computable.snd)
    refine (computablePred_comp hzpec hmap).of_eq fun s => ?_
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, (loc.interpQpExp_iff s.1 s.2 hp).2 h⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, (loc.interpQpExp_iff s.1 s.2 hp).1 h⟩
  · have hmap : Computable (fun s : ℕ × ℕ => (s.1, loc.interpZpEp s.1 s.2)) :=
      Computable.fst.pair (loc.interpZpEp_comp.comp Computable.fst Computable.snd)
    refine (computablePred_comp hzpec hmap).of_eq fun s => ?_
    constructor
    · rintro ⟨hp, h⟩; exact ⟨hp, (loc.interpZpEp_iff s.1 s.2 hp).2 h⟩
    · rintro ⟨hp, h⟩; exact ⟨hp, (loc.interpZpEp_iff s.1 s.2 hp).1 h⟩
  · intro p hp K
    have hmap : Computable (fun φ : ℕ => (p, loc.interpFinExt K φ)) :=
      (Computable.const p).pair (loc.interpFinExt_comp K)
    refine (computablePred_comp hzpec hmap).of_eq fun φ => ?_
    constructor
    · rintro ⟨_, h⟩; exact (loc.interpFinExt_iff K φ hp).2 h
    · intro h; exact ⟨hp, (loc.interpFinExt_iff K φ hp).1 h⟩

end ExponentialAKE
