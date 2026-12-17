/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Source revision with the Apache-2.0 license and NOTICE:
https://github.com/lefttosolve2/open-math-agents/tree/bdd399ae9a0f63504cc1d82c6154ea4a1460efb3
Adapted from the marked chief-factor proof in
https://github.com/lefttosolve2/open-math-agents/pull/39561.
The source theorem is due to Dolcruz, with chief-series counting by
nathanrblum-lab and a representation bound adapted from wispiANt.
-/
module

public import Erdos1160.PrescribedSylowChiefPackets

/-! # The marked chief-factor recurrence at fixed terminal order -/

public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

open Erdos1160ChiefSeries

private theorem radicalQuotientOrder_le {J : Type} {n d : ℕ} {P : J → FiniteGrp.{0}}
    (M : RadicalMarked n d P) : d ≤ n := by
  let R := solvableRadical M.group
  have hcard : Nat.card (M.group ⧸ R) = d := M.property
  have hprod := R.card_eq_card_quotient_mul_card_subgroup
  rw [M.card_eq, hcard] at hprod
  calc
    d = d * 1 := (Nat.mul_one d).symm
    _ ≤ d * Nat.card R := Nat.mul_le_mul_left _ Nat.card_pos
    _ = n := hprod.symm

private theorem count_by_fibers {X Y : Type*} [Fintype Y] (f : X → Y)
    (fiberFinite : ∀ y, Finite {x : X // f x=y}) :
    Finite X ∧ Nat.card X = ∑ y : Y, Nat.card {x : X // f x=y} := by
  let (y : Y) : Finite {x : X // f x=y} := fiberFinite y
  let e : X ≃ ((y : Y) × {x : X // f x=y}) :=
    { toFun := fun x => ⟨f x,x,rfl⟩
      invFun := fun z => z.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨y,x,rfl⟩; rfl }
  exact ⟨Finite.of_injective e e.injective, (Nat.card_congr e).trans Nat.card_sigma⟩

private abbrev ChiefSize (n : ℕ) := { k : Fin (n+1) // 1 < k.val }
private abbrev LabelCode {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) :=
  (j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val)

private def labelCodeEquiv {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) :
    ChiefLabel n P ≃ LabelCode n P where
  toFun d := ⟨d.coordinate,⟨⟨d.k, Nat.lt_succ_of_le d.k_le⟩,d.k_gt⟩,d.kernels⟩
  invFun z := ⟨z.1,z.2.1.val.val,z.2.1.property,Nat.le_of_lt_succ z.2.1.val.isLt,z.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨j, ⟨⟨k,hk⟩,g⟩,l⟩; rfl

/-- A logarithmic loss of one chief kernel pays for the count of actions, all
marks, kernel embeddings, and the choice of prime and kernel order. -/
private theorem block_cost_exponent {n k r : ℕ} (k_gt : 1 < k) (k_le : k ≤ n) (hn : n ≤ 2^r) :
    2^(Nat.log 2 k*r) * ((n/k) * k^(3*r) * 2^(10*r*Nat.log 2 (n/k))) * 2^(2*r) ≤
      2^(10*r*Nat.log 2 n) := by
  let a := Nat.log 2 k
  let t := Nat.log 2 (n/k)
  have pos : 0 < n/k := Nat.div_pos k_le (by omega)
  have as : 1 ≤ a := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have loss : a+t ≤ Nat.log 2 n :=
    (chief_factor_log_drop (by omega : k ≠ 0) pos.ne').trans
      (Nat.log_mono_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n k))
  have ksize : k ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have rsize : n/k ≤ 2^r := (Nat.div_le_self n k).trans hn
  calc
    _ ≤ 2^(a*r) * (2^r * (2^(a+1))^(3*r) * 2^(10*r*t)) * 2^(2*r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul rsize (Nat.pow_le_pow_left ksize _))))
    _ = 2^(a*r+r+(a+1)*(3*r)+10*r*t+2*r) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      nlinarith only [Nat.le_mul_of_pos_right r as, Nat.mul_le_mul_left (10*r) loss])

set_option maxHeartbeats 2000000 in
/-- Strong induction on the marked group order. The logarithmic order drop
pays for the finite quotient fibers and for all kernel choices at each step. -/
theorem radicalMarked_recursive_bound {J : Type} [Fintype J] [DecidableEq J]
    (prime : J → ℕ) (pr : ∀ j, (prime j).Prime) (different : Function.Injective prime)
    (r : ℕ) (number : Fintype.card J ≤ r) (d T : ℕ)
    (terminal : ∀ P : J → FiniteGrp.{0}, PrescribedSylowSizes prime d P → d < 2 ^ r →
      Finite (RadicalMarkedClass d d P) ∧ Nat.card (RadicalMarkedClass d d P) ≤ T) :
    ∀ n (P : J → FiniteGrp.{0}), PrescribedSylowSizes prime n P → n < 2 ^ r → d ≤ n →
      Finite (RadicalMarkedClass n d P) ∧
        Nat.card (RadicalMarkedClass n d P) ≤ T * 2 ^ (10 * r * Nat.log 2 n) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P valid lt hdn
    by_cases h : n = d
    · subst n
      obtain ⟨hf, hc⟩ := terminal P valid lt
      refine ⟨hf, hc.trans ?_⟩
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left T (Nat.one_le_two_pow (n := 10 * r * Nat.log 2 d))
    have hlt : d < n := lt_of_le_of_ne hdn (Ne.symm h)
    let X := RadicalMarkedClass n d P
    let C := LabelCode n P
    let e := labelCodeEquiv n P
    have packets (x : X) := exists_chief_packet prime pr different valid hlt x
    choose lab labPacket using packets
    let tag (x : X) : C := e (lab x)
    let B (c : C) := {x : X // tag x = c}
    let D (c : C) := e.symm c
    have data (c : C) (x : B c) : ChiefPacket prime x.val (D c) := by
      have eq : lab x.val = D c := by
        have h := congrArg e.symm x.property
        change e.symm (e (lab x.val)) = D c at h
        simpa only [Equiv.symm_apply_apply] using h
      exact eq ▸ (labPacket x.val).some
    have fibers (c : C) : Finite (B c) ∧ Nat.card (B c) ≤
        (n/(D c).k) * (D c).k^(3*r) * (T * 2^(10*r*Nat.log 2 (n/(D c).k))) := by
      by_cases inhabited : Nonempty (B c)
      swap
      · let empty : IsEmpty (B c) := ⟨fun x => inhabited ⟨x⟩⟩
        exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩
      let sample := Classical.choice inhabited
      have smaller : n/(D c).k < n := Nat.div_lt_self valid.positive (D c).k_gt
      have sub := ih _ smaller _ (data c sample).target_valid (smaller.trans lt)
        (radicalQuotientOrder_le (data c sample).target)
      let Y := RadicalMarkedClass (n / (D c).k) d (D c).models
      let _ : Finite Y := sub.1
      let _ : Fintype Y := Fintype.ofFinite Y
      let qtag (x : B c) : Y := Quotient.mk _ (data c x).target
      have qfib (y : Y) : Finite {x : B c // qtag x=y} ∧
          Nat.card {x : B c // qtag x=y} ≤ (n/(D c).k) * (D c).k^(3*r) := by
        exact marked_packet_fiber_bound prime pr different valid lt number (D c)
          (fun z : {x : B c // qtag x=y} => z.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun z => data c z.val) y (fun z => z.property)
      have counts := count_by_fibers qtag (fun y => (qfib y).1)
      refine ⟨counts.1, ?_⟩
      calc
        _ = ∑ y : Y, Nat.card {x : B c // qtag x=y} := counts.2
        _ ≤ ∑ _y : Y, (n/(D c).k) * (D c).k^(3*r) := Finset.sum_le_sum (fun y _ => (qfib y).2)
        _ = ((n/(D c).k) * (D c).k^(3*r)) * Nat.card Y := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
          simp [mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ sub.2
    let (j : J) (k : ChiefSize n) : Finite (KernelLabel P j k.val.val) :=
      (kernelLabel_finite_card P j k.val.val).1
    let (j : J) (k : ChiefSize n) : Fintype (KernelLabel P j k.val.val) := Fintype.ofFinite _
    let _ : Fintype C := inferInstanceAs (Fintype ((j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val)))
    have total := count_by_fibers tag (fun c => (fibers c).1)
    refine ⟨total.1, ?_⟩
    have block (j : J) (z : ChiefSize n) :
        (∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩)) * 2^(2*r) ≤
          (T * 2^(10*r*Nat.log 2 n)) := by
      let k := z.val.val
      have k_gt : 1 < k := z.property
      have k_le : k ≤ n := Nat.le_of_lt_succ z.val.isLt
      have pcard : Nat.card (P j) ≤ 2^r := by
        rw [valid.size]
        exact (Nat.le_of_dvd valid.positive (Nat.ordProj_dvd n _)).trans lt.le
      have nK : Nat.card (KernelLabel P j k) ≤ 2^(Nat.log 2 k*r) := by
        calc
          _ ≤ Nat.card (P j)^Nat.log 2 k := (kernelLabel_finite_card P j k).2
          _ ≤ (2^r)^Nat.log 2 k := Nat.pow_le_pow_left pcard _
          _ = _ := by rw [← pow_mul, mul_comm r]
      have sumK : (∑ K : KernelLabel P j k, Nat.card (B ⟨j,z,K⟩)) ≤
          2^(Nat.log 2 k*r) * ((n/k) * k^(3*r) * (T * 2^(10*r*Nat.log 2 (n/k)))) := by
        calc
          _ ≤ ∑ _K : KernelLabel P j k, (n/k) * k^(3*r) * (T * 2^(10*r*Nat.log 2 (n/k))) :=
            Finset.sum_le_sum (fun K _ => (fibers ⟨j,z,K⟩).2)
          _ = Nat.card (KernelLabel P j k) * ((n/k) * k^(3*r) * (T * 2^(10*r*Nat.log 2 (n/k)))) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
            rfl
          _ ≤ _ := Nat.mul_le_mul_right _ nK
      refine (Nat.mul_le_mul_right _ sumK).trans ?_
      calc
        _ = T * (2 ^ (Nat.log 2 k * r) * ((n / k) * k ^ (3 * r) *
            2 ^ (10 * r * Nat.log 2 (n / k))) * 2 ^ (2 * r)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left T (block_cost_exponent k_gt k_le lt.le)
    have hcodes : Nat.card X = ∑ j : J, ∑ z : ChiefSize n,
        ∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩) := by
      rw [total.2]
      change (∑ c : (j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val), Nat.card (B c)) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_sigma]
    have hsz : Fintype.card (ChiefSize n) ≤ 2^r := by
      have h := Fintype.card_subtype_le (fun k : Fin (n+1) => 1 < k.val)
      exact h.trans (by simpa using lt)
    have nout : Fintype.card J * Fintype.card (ChiefSize n) ≤ 2^(2*r) := by
      calc
        _ ≤ 2^r * 2^r := Nat.mul_le_mul (number.trans r.lt_two_pow_self.le) hsz
        _ = _ := by rw [← pow_add, two_mul]
    have hmul : Nat.card X * 2^(2*r) ≤ (T * 2^(10*r*Nat.log 2 n)) * 2^(2*r) := by
      rw [hcodes]
      simp only [Finset.sum_mul]
      calc
        _ ≤ ∑ _j : J, ∑ _z : ChiefSize n, (T * 2^(10*r*Nat.log 2 n)) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro z _
          have h := block j z
          simpa only [Finset.sum_mul] using h
        _ = (T * 2^(10*r*Nat.log 2 n)) * (Fintype.card J * Fintype.card (ChiefSize n)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ nout
    exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)


end Erdos1160

/-- info: 'Erdos1160.radicalMarked_recursive_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.radicalMarked_recursive_bound
