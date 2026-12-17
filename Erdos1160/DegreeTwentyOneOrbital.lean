module

public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic

/-!
# Sparse orbitals for binary point stabilizers in degree twenty-one
-/

@[expose] public section

open Finset MulAction

namespace Erdos1160

local instance degreeTwentyOneOrbitalPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {G X : Type*} [Group G] [MulAction G X]

private abbrev Orbital (G X : Type*) [Group G] [MulAction G X] :=
  orbitRel.Quotient G (X × X)

private def orbitalTransposeMap : Orbital G X → Orbital G X :=
  Quotient.map' Prod.swap fun _ _ h => by
    obtain ⟨g, hg⟩ := orbitRel_apply.mp h
    exact orbitRel_apply.mpr ⟨g, congrArg Prod.swap hg⟩

private theorem orbitalTransposeMap_involutive :
    Function.Involutive (orbitalTransposeMap (G := G) (X := X)) := by
  intro a
  refine Quotient.inductionOn' a ?_
  rintro ⟨i, j⟩
  rfl

private def orbitalTranspose : Equiv.Perm (Orbital G X) :=
  ⟨orbitalTransposeMap, orbitalTransposeMap, orbitalTransposeMap_involutive,
    orbitalTransposeMap_involutive⟩

private theorem two_dvd_card_of_fixed_free_involver {Y : Type*} [Finite Y]
    (e : Equiv.Perm Y) (he : Function.Involutive e) (hfix : ∀ y, e y ≠ y) :
    2 ∣ Nat.card Y := by
  let K := Subgroup.zpowers e
  have he2 : e ^ 2 = 1 := by
    ext y
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using he y
  have hK : IsPGroup 2 K := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [pow_one, Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr he2)
  have hnone : IsEmpty (fixedPoints K Y) := by
    refine ⟨fun y => hfix y.val ?_⟩
    let g : K := ⟨e, Subgroup.mem_zpowers e⟩
    exact mem_fixedPoints.mp y.property g
  have h := hK.card_modEq_card_fixedPoints Y
  rw [Nat.card_eq_zero.mpr (Or.inl hnone)] at h
  exact Nat.modEq_zero_iff_dvd.mp h

/-- In degree twenty-one, a transitive action with a binary stabilizer
and no second fixed vertex has a directed orbital of valency two or
a self-paired orbital of valency four. -/
theorem exists_directed_two_or_symmetric_four [Finite X] [IsPretransitive G X]
    (x : X) (hcard : Nat.card X = 21) (hH : IsPGroup 2 (stabilizer G x))
    (hfixed : ∀ y : X, Nat.card (orbit (stabilizer G x) y) = 1 → y = x) :
    ∃ y : X, y ≠ x ∧ (Nat.card (orbit (stabilizer G x) y) = 2 ∨
      Nat.card (orbit (stabilizer G x) y) = 4 ∧ (y, x) ∈ orbit G (x, y)) := by
  classical
  let H := stabilizer G x
  let O := Orbital G X
  let q (p : X × X) : O := Quotient.mk'' p
  let root (y : X) := q (x, y)
  let F (b : O) := {y : X // root y = b}
  let d (b : O) := Nat.card (F b)
  let τ : Equiv.Perm O := orbitalTranspose
  let b0 := root x
  have hτ (p : X × X) : τ (q p) = q p.swap := rfl
  have hτ2 (b : O) : τ (τ b) = b := orbitalTransposeMap_involutive b
  have hτ0 : τ b0 = b0 := rfl
  have hroot (y z : X) : root z = root y ↔ z ∈ orbit H y := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact' h
      exact ⟨⟨g, congrArg Prod.fst hg⟩, congrArg Prod.snd hg⟩
    · rintro ⟨g, hg⟩
      exact Quotient.sound' ⟨g.val, Prod.ext g.property hg⟩
  have hdegree (y : X) : d (root y) = Nat.card (orbit H y) :=
    Nat.card_congr (Equiv.subtypeEquivRight (hroot y))
  have hd0 : d b0 = 1 := by
    let : Fintype (orbit H x) := Fintype.ofFinite _
    rw [hdegree x, Nat.card_eq_fintype_card]
    exact mem_fixedPoints_iff_card_orbit_eq_one.mp (fun g : H => g.property)
  have hsurj : Function.Surjective root := by
    intro b
    refine Quotient.inductionOn' b ?_
    rintro ⟨i, j⟩
    obtain ⟨g, hg⟩ := exists_smul_eq G x i
    refine ⟨g⁻¹ • j, Quotient.sound' ⟨g⁻¹, ?_⟩⟩
    exact Prod.ext (show g⁻¹ • i = x by rw [← hg, inv_smul_smul]) rfl
  obtain ⟨shift, hshift⟩ := Classical.axiomOfChoice (fun i : X => exists_smul_eq G x i)
  have hcardPair (b : O) : Nat.card {p : X × X // q p = b} = Nat.card X * d b := by
    let e : X × F b ≃ {p : X × X // q p = b} :=
      { toFun := fun v => ⟨(v.1, shift v.1 • v.2.val), by
          have h : q (v.1, shift v.1 • v.2.val) = root v.2.val :=
            Quotient.sound' ⟨shift v.1, Prod.ext (hshift v.1) rfl⟩
          exact h.trans v.2.property⟩
        invFun := fun p => ⟨p.val.1, ⟨(shift p.val.1)⁻¹ • p.val.2, by
          have h : root ((shift p.val.1)⁻¹ • p.val.2) = q p.val :=
            Quotient.sound' ⟨(shift p.val.1)⁻¹, Prod.ext
              ((congrArg ((shift p.val.1)⁻¹ • ·) (hshift p.val.1).symm).trans
                (inv_smul_smul _ _)) rfl⟩
          exact h.trans p.property⟩⟩
        left_inv := fun v => Prod.ext rfl (Subtype.ext (inv_smul_smul _ _))
        right_inv := fun p => Subtype.ext (Prod.ext rfl (smul_inv_smul _ _)) }
    rw [← Nat.card_congr e, Nat.card_prod]
  have hdτ (b : O) : d (τ b) = d b := by
    let e : {p : X × X // q p = b} ≃ {p : X × X // q p = τ b} :=
      Equiv.subtypeEquiv (Equiv.prodComm X X) fun p => by
        change q p = b ↔ q p.swap = τ b
        rw [← hτ]
        exact τ.injective.eq_iff.symm
    have h := Nat.card_congr e
    rw [hcardPair b, hcardPair (τ b)] at h
    exact (Nat.eq_of_mul_eq_mul_left (by rw [hcard]; decide : 0 < Nat.card X) h).symm
  let : Fintype O := Fintype.ofFinite _
  have htotal : ∑ b : O, d b = 21 := calc
    _ = Nat.card (Σ b : O, F b) := Nat.card_sigma.symm
    _ = Nat.card X := Nat.card_congr (Equiv.sigmaFiberEquiv root)
    _ = _ := hcard
  let I : Finset O := Finset.univ.erase b0
  have hsum : ∑ b ∈ I, d b = 20 := by
    have he := Finset.sum_erase_add Finset.univ d (Finset.mem_univ b0)
    change (∑ b ∈ I, d b) + d b0 = ∑ b : O, d b at he
    rw [hd0, htotal] at he
    omega
  by_cases htwo : ∃ b : O, d b = 2
  · obtain ⟨b, hb⟩ := htwo
    obtain ⟨y, hy⟩ := hsurj b
    have hdy : Nat.card (orbit H y) = 2 := (hdegree y).symm.trans (hy.symm ▸ hb)
    refine ⟨y, ?_, Or.inl hdy⟩
    intro hyx
    have hc : Nat.card (orbit H x) = 2 := hyx ▸ hdy
    rw [← hdegree x, hd0] at hc
    contradiction
  let J := I.filter fun b => d b = 4
  have hsum4 : ∑ b ∈ J, d b = 4 * J.card := by
    calc
      _ = ∑ _b ∈ J, 4 := Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2
      _ = J.card * 4 := Finset.sum_const_nat fun _ _ => rfl
      _ = _ := Nat.mul_comm _ _
  have hdvd8 : 8 ∣ ∑ b ∈ I.filter (fun b => d b ≠ 4), d b := by
    apply Finset.dvd_sum
    intro b hb
    obtain ⟨hI, h4⟩ := Finset.mem_filter.mp hb
    have hb0 : b ≠ b0 := (Finset.mem_erase.mp hI).1
    obtain ⟨y, hy⟩ := hsurj b
    obtain ⟨n, hn⟩ := hH.card_orbit y
    have hdy : d b = 2 ^ n := by rw [← hy, hdegree, hn]
    have hn0 : n ≠ 0 := by
      intro h
      have h1 : Nat.card (orbit H y) = 1 := by rw [hn, h, pow_zero]
      exact hb0 (hy.symm.trans (congrArg root (hfixed y h1)))
    have hn1 : n ≠ 1 := by
      intro h
      exact htwo ⟨b, by simpa only [h, pow_one] using hdy⟩
    have hn2 : n ≠ 2 := by
      intro h
      exact h4 (by simpa only [h, show (2 : ℕ) ^ 2 = 4 by decide] using hdy)
    rw [hdy, show (8 : ℕ) = 2 ^ 3 by decide]
    exact pow_dvd_pow 2 (by omega)
  have hodd : ¬ 2 ∣ J.card := by
    rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hdvd8
    have he := Finset.sum_filter_add_sum_filter_not I (fun b => d b = 4) d
    change (∑ b ∈ J, d b) + (∑ b ∈ I.filter (fun b => d b ≠ 4), d b) = ∑ b ∈ I, d b at he
    rw [hsum4, hsum, hi, hj] at he
    omega
  let swap (b : J) : J := ⟨τ b.val, by
    have hb := Finset.mem_filter.mp b.property
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro he
      have he' : τ b.val = τ b0 := he.trans hτ0.symm
      exact (Finset.mem_erase.mp hb.1).1 (τ.injective he')
    · exact (hdτ b.val).trans hb.2⟩
  have hswap : Function.Involutive swap := fun b => Subtype.ext (hτ2 b.val)
  let e : Equiv.Perm J := ⟨swap, swap, hswap, hswap⟩
  have hsym : ∃ b : J, τ b.val = b.val := by
    by_contra h
    have he : Function.Involutive e := hswap
    have hno (b : J) : e b ≠ b := fun hb => h ⟨b, congrArg Subtype.val hb⟩
    have hd := two_dvd_card_of_fixed_free_involver e he hno
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hd
    exact hodd hd
  obtain ⟨b, hb⟩ := hsym
  obtain ⟨y, hy⟩ := hsurj b.val
  have hJ := Finset.mem_filter.mp b.property
  have hdy : Nat.card (orbit H y) = 4 := (hdegree y).symm.trans (hy.symm ▸ hJ.2)
  refine ⟨y, ?_, Or.inr ⟨hdy, ?_⟩⟩
  · intro hyx
    have hc : Nat.card (orbit H x) = 4 := hyx ▸ hdy
    rw [← hdegree x, hd0] at hc
    contradiction
  have hsame : q (y, x) = q (x, y) := by
    have he : τ (root y) = root y := hy.symm ▸ hb
    exact he
  exact Quotient.exact' hsame

end Erdos1160

/-- info: 'Erdos1160.exists_directed_two_or_symmetric_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_directed_two_or_symmetric_four
