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

public import Erdos1160.PrescribedSylowChiefFiber
public import Erdos1160.InjectivelyMarkedGroup
public import Erdos1160.SolvableRadicalChiefFactorRecurrence

import Erdos1160.SolvableChiefFactor

/-! # Marked chief factors inside the solvable radical -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Erdos1160ChiefSeries

abbrev RadicalMarked (n d : ℕ) {J : Type} (P : J → FiniteGrp.{0}) :=
  InjectivelyMarkedGroup (HasSolvableRadicalQuotientOrder d) n (fun j => (P j : Type))

abbrev radicalMarkedSetoid (n d : ℕ) {J : Type} (P : J → FiniteGrp.{0}) :=
  injectivelyMarkedGroupSetoid (HasSolvableRadicalQuotientOrder d) n (fun j => (P j : Type))

abbrev RadicalMarkedClass (n d : ℕ) {J : Type} (P : J → FiniteGrp.{0}) :=
  InjectivelyMarkedGroupClass (HasSolvableRadicalQuotientOrder d) n (fun j => (P j : Type))

structure PrescribedSylowSizes {J : Type} (prime : J → ℕ) (n : ℕ) (P : J → FiniteGrp.{0}) : Prop where
  positive : 0 < n
  size : ∀ j, Nat.card (P j) = prime j ^ n.factorization (prime j)
  cover : ∀ p : ℕ, p.Prime → p ∣ n → ∃ j, prime j = p

structure ChiefLabel {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) where
  coordinate : J
  k : ℕ
  k_gt : 1 < k
  k_le : k ≤ n
  kernels : KernelLabel P coordinate k

noncomputable def ChiefLabel.models {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}}
    (D : ChiefLabel n P) (j : J) : FiniteGrp.{0} := D.kernels.models j

noncomputable def ChiefLabel.quotientMap {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}}
    (D : ChiefLabel n P) (j : J) : P j →* D.models j := by
  let _ := D.kernels.normal j
  exact QuotientGroup.mk' (D.kernels.K j)

/-- Data for one step of the chief-kernel encoding of a marked group. -/
structure ChiefPacket {J : Type} {n d : ℕ} {P : J → FiniteGrp.{0}} (prime : J → ℕ)
    (x : RadicalMarkedClass n d P) (D : ChiefLabel n P) where
  source : RadicalMarked n d P
  source_class : Quotient.mk (radicalMarkedSetoid n d P) source = x
  target : RadicalMarked (n / D.k) d D.models
  target_valid : PrescribedSylowSizes prime (n / D.k) D.models
  π : source.group →* target.group
  surj : Function.Surjective π
  contain : π.ker ≤ (source.mark D.coordinate).range
  kerLabel : ∀ j, D.kernels.K j = (π.comp (source.mark j)).ker
  elementary : IsMulCommutative π.ker ∧ ∀ a : π.ker, a^(prime D.coordinate) = 1
  minimal : ∀ B : Subgroup source.group, B.Normal → B ≤ π.ker → B = ⊥ ∨ B = π.ker
  mark_project : ∀ j, π.comp (source.mark j) = (target.mark j).comp (D.quotientMap j)

private theorem elementary_of_equiv_elementaryAbelianCoordinates
    {A : Type*} [Group A] {p k : ℕ} (hp : p.Prime)
    (e : A ≃* ElementaryAbelianCoordinates p k) :
    IsMulCommutative A ∧ ∀ a : A, a ^ p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨IsMulCommutative.of_comm (fun x y => e.injective (by simp only [map_mul, mul_comm])), ?_⟩
  intro a
  apply e.injective
  rw [map_pow, map_one]
  change Multiplicative.ofAdd (p • Multiplicative.toAdd (e a)) = Multiplicative.ofAdd 0
  congr 1
  ext i
  simp

set_option maxHeartbeats 2000000 in
/-- A marked group above its radical quotient order has a chief factor in its radical. -/
theorem exists_chief_packet {J : Type} {n d : ℕ} {P : J → FiniteGrp.{0}} (prime : J → ℕ)
    (pr : ∀ j, (prime j).Prime) (distinct : Function.Injective prime)
    (valid : PrescribedSylowSizes prime n P) (hsmall : d < n) (x : RadicalMarkedClass n d P) :
    ∃ D : ChiefLabel n P, Nonempty (ChiefPacket prime x D) := by
  classical
  let M := Quotient.out x
  have hcM : Quotient.mk (radicalMarkedSetoid n d P) M = x := Quotient.out_eq' x
  let R := solvableRadical M.group
  have hRne : R ≠ ⊥ := by
    intro hR
    have hcard : Nat.card R = 1 := by rw [hR, Subgroup.card_bot]
    have hprod := R.card_eq_card_quotient_mul_card_subgroup
    have hterminal : Nat.card (M.group ⧸ R) = d := M.property
    rw [hcard, mul_one, M.card_eq, hterminal] at hprod
    omega
  obtain ⟨A, p, b, normal, hAR, notBot, minA, pp, _, _, ⟨coordinates⟩⟩ :=
    exists_minimal_normal_elementary_abelian R hRne
  let _ : A.Normal := normal
  let _ : Group.IsSolvable A := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hAR) (Subgroup.inclusion_injective hAR)
  obtain ⟨comm, elem⟩ := elementary_of_equiv_elementaryAbelianCoordinates pp coordinates
  let _ : Fact p.Prime := ⟨pp⟩
  have cover (p : ℕ) (hp : p.Prime) (h : p ∣ Nat.card M.group) : ∃ j, prime j=p :=
    valid.cover p hp (M.card_eq ▸ h)
  have cardSylow (j : J) : Nat.card (P j) = prime j ^ (Nat.card M.group).factorization (prime j) := by
    rw [M.card_eq]
    exact valid.size j
  obtain ⟨j₀,jp,contain,L,kerEq⟩ := single_changed_sylow P prime pr distinct cover cardSylow
    M.mark M.mark_injective A notBot elem
  let k := Nat.card A
  have k_gt : 1 < k := (Subgroup.one_lt_card_iff_ne_bot A).mpr notBot
  have k_le : k ≤ n := A.card_le_card_group.trans_eq M.card_eq
  let D : ChiefLabel n P := ⟨j₀,k,k_gt,k_le,L⟩
  have mulOrder : k * A.index = n := A.card_mul_index.trans M.card_eq
  have qOrder : A.index = n/k := by
    have e := congrArg (fun u : ℕ => u/k) mulOrder
    rwa [Nat.mul_div_cancel_left _ (by omega : 0 < k)] at e
  let π := QuotientGroup.mk' A
  let _ (j : J) : (D.kernels.K j).Normal := D.kernels.normal j
  let transport (j : J) := QuotientGroup.quotientMulEquivOfEq (kerEq j)
  let target : RadicalMarked (n / D.k) d D.models :=
    { group := FiniteGrp.of (M.group ⧸ A)
      card_eq := A.index_eq_card.symm.trans qOrder
      property := (Nat.card_congr (quotientSolvableRadicalEquiv A).toEquiv).trans M.property
      mark := fun j => (QuotientGroup.kerLift (π.comp (M.mark j))).comp (transport j).toMonoidHom
      mark_injective := fun j => (QuotientGroup.kerLift_injective _).comp (transport j).injective }
  have target_positive : 0 < n/D.k := target.card_eq ▸ Nat.card_pos
  have target_cover (l : ℕ) (lp : l.Prime) (dv : l ∣ n/D.k) : ∃ j, prime j=l := by
    apply valid.cover l lp
    have factored : D.k * (n/D.k) = n := qOrder ▸ mulOrder
    exact dv.trans ⟨D.k, factored.symm.trans (Nat.mul_comm _ _)⟩
  have target_shape (j : J) : Nat.card (D.models j) = prime j ^ (n/D.k).factorization (prime j) := by
    let _ : Fact (prime j).Prime := ⟨pr j⟩
    have cardTransport := Nat.card_congr (transport j).toEquiv
    exact cardTransport.trans ((quotient_sylow_mark_card (M.mark j) (M.mark_injective j)
      (cardSylow j) A).trans (by rw [← target.card_eq]; rfl))
  refine ⟨D, ⟨{
    source := M
    source_class := hcM
    target := target
    target_valid := ⟨target_positive,target_shape,target_cover⟩
    π := π
    surj := QuotientGroup.mk'_surjective A
    contain := ?_
    kerLabel := kerEq
    elementary := ?_
    minimal := ?_
    mark_project := ?_ }⟩⟩
  · change π.ker ≤ _
    rw [QuotientGroup.ker_mk']
    exact contain
  · change IsMulCommutative π.ker ∧ ∀ a : π.ker, a^(prime j₀) = 1
    rw [QuotientGroup.ker_mk', jp]
    exact ⟨comm,elem⟩
  · change ∀ B : Subgroup M.group, B.Normal → B ≤ π.ker → B = ⊥ ∨ B = π.ker
    rw [QuotientGroup.ker_mk']
    exact minA
  · intro j
    apply MonoidHom.ext
    intro a
    change (π.comp (M.mark j)) a =
      QuotientGroup.kerLift (π.comp (M.mark j)) (transport j (QuotientGroup.mk a))
    rw [QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.kerLift_mk]

theorem marked_packet_fiber_bound {J : Type} {I : Type*} [Fintype J] [DecidableEq J]
    {P : J → FiniteGrp.{0}} {n d r : ℕ} (prime : J → ℕ) (pr : ∀ j, (prime j).Prime)
    (distinctPrimes : Function.Injective prime) (valid : PrescribedSylowSizes prime n P)
    (bound : n < 2^r) (number : Fintype.card J ≤ r)
    (D : ChiefLabel n P) (x : I → RadicalMarkedClass n d P) (inj : Function.Injective x)
    (packet : ∀ i : I, ChiefPacket prime (x i) D) (y : RadicalMarkedClass (n / D.k) d D.models)
    (same : ∀ i : I, Quotient.mk (radicalMarkedSetoid (n / D.k) d D.models) (packet i).target = y) :
    Finite I ∧ Nat.card I ≤ (n/D.k) * D.k^(3*r) := by
  classical
  let Q := Quotient.out y
  have orig : Quotient.mk (radicalMarkedSetoid (n / D.k) d D.models) Q = y := Quotient.out_eq' y
  have equiv (i : I) : ∃ e : (packet i).target.group ≃* Q.group,
      ∀ j a, e ((packet i).target.mark j a) = Q.mark j a :=
    Quotient.exact ((same i).trans orig.symm)
  choose toQ respects using equiv
  let projections (i : I) := (toQ i).toMonoidHom.comp (packet i).π
  let marks (i : I) := (packet i).source.mark
  have proj_surj (i : I) : Function.Surjective (projections i) :=
    (toQ i).surjective.comp (packet i).surj
  have ker_base (i : I) {z : (packet i).source.group} :
      projections i z = 1 ↔ (packet i).π z = 1 := by
    change toQ i ((packet i).π z) = 1 ↔ _
    rw [← (toQ i).map_one, (toQ i).injective.eq_iff]
  have same_ker (i : I) : (projections i).ker = (packet i).π.ker := by
    ext z
    simp only [MonoidHom.mem_ker, ker_base]
  have same_marked_ker (i : I) (j : J) :
      ((projections i).comp (marks i j)).ker = ((packet i).π.comp ((packet i).source.mark j)).ker := by
    ext z
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, marks, ker_base]
  have cardP : Nat.card (P D.coordinate) ≤ 2^r := by
    rw [valid.size]
    exact (Nat.le_of_dvd valid.positive (Nat.ordProj_dvd n _)).trans bound.le
  have cop (j : J) (hj : j ≠ D.coordinate) : ¬ prime D.coordinate ∣ Nat.card (P j) := by
    rw [valid.size]
    have ne : prime D.coordinate ≠ prime j := fun h => hj (distinctPrimes h).symm
    have co := Nat.coprime_pow_primes 1 (n.factorization (prime j)) (pr D.coordinate) (pr j) ne
    apply (pr D.coordinate).coprime_iff_not_dvd.mp
    simpa using co
  let p := prime D.coordinate
  let _ : Fact p.Prime := ⟨pr D.coordinate⟩
  let ψ (j : J) : P j →* Q.group := (Q.mark j).comp (D.quotientMap j)
  have projecting (i : I) (j : J) : (projections i).comp (marks i j) = ψ j := by
    apply MonoidHom.ext
    intro a
    have h := DFunLike.congr_fun ((packet i).mark_project j) a
    change (packet i).π ((packet i).source.mark j a) = (packet i).target.mark j (D.quotientMap j a) at h
    change toQ i ((packet i).π ((packet i).source.mark j a)) = Q.mark j (D.quotientMap j a)
    rw [h, respects]
  have unique (i i' : I) (e : (packet i).source.group ≃* (packet i').source.group)
      (h : ∀ j a, e (marks i j a) = marks i' j a) : i=i' := by
    apply inj
    rw [← (packet i).source_class, ← (packet i').source_class]
    exact Quotient.sound ⟨e,h⟩
  have hsz (i : I) : Nat.card (P D.coordinate) = p^(Nat.card (packet i).source.group).factorization p := by
    rw [(packet i).source.card_eq]
    exact valid.size _
  obtain ⟨fi,count⟩ := fixed_label_quotient_family_bound (p := p) D.kernels (D.k_le.trans bound.le) D.k_gt
    number cardP cop (fun i => (packet i).source.group) Q.group projections proj_surj marks
    (fun i j => (packet i).source.mark_injective j) hsz
    (fun i => (same_ker i).symm ▸ (packet i).contain)
    (fun i j => ((packet i).kerLabel j).trans (same_marked_ker i j).symm)
    (fun i => (same_ker i).symm ▸ (packet i).elementary)
    (fun i => (same_ker i).symm ▸ (packet i).minimal) ψ projecting unique
  exact ⟨fi, by simpa only [Q.card_eq] using count⟩


end Erdos1160


/-- info: 'Erdos1160.exists_chief_packet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_chief_packet

/-- info: 'Erdos1160.marked_packet_fiber_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.marked_packet_fiber_bound
