module

public import Erdos1160.OddTwentyOnePrimitiveCore

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# A suborbit of size two or four in a degree-twenty-one action
-/

@[expose] public section

namespace Erdos1160

open Finset MulAction

local instance oddTwentyOneSmallSuborbitPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A binary point stabilizer of a degree-twenty-one action with exactly
one fixed point has an orbit of size two or four. -/
theorem exists_suborbit_card_two_or_four_of_unique_fixed_point
    {P X : Type*} [Group P] [Finite P] [Finite X] [MulAction P X] {u : ℕ}
    (hP : Nat.card P = 2 ^ u) (hX : Nat.card X = 21) (o : X)
    (ho : o ∈ fixedPoints P X) (hfixed : ∀ x ∈ fixedPoints P X, x = o) :
    ∃ x : X, x ≠ o ∧ (Nat.card (orbit P x) = 2 ∨ Nat.card (orbit P x) = 4) := by
  classical
  by_contra! hsmall
  let Ω := orbitRel.Quotient P X
  let oΩ : Ω := Quotient.mk'' o
  let : Fintype Ω := Fintype.ofFinite Ω
  let (ω : Ω) : Fintype (orbit P ω.out) := Fintype.ofFinite _
  let f (ω : Ω) := Nat.card (orbit P ω.out)
  have hoΩ : oΩ.out = o := by
    have hm : oΩ.out ∈ orbit P o :=
      Quotient.exact' (show (Quotient.mk'' oΩ.out : Ω) = Quotient.mk'' o from Quotient.out_eq' _)
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
    exact hg.symm.trans (mem_fixedPoints.mp ho g)
  have hroot : f oΩ = 1 := by
    rw [show f oΩ = Nat.card (orbit P oΩ.out) from rfl, Nat.card_eq_fintype_card]
    exact mem_fixedPoints_iff_card_orbit_eq_one.mp (hoΩ.symm ▸ ho)
  have hsum : Nat.card X = ∑ ω : Ω, f ω := by
    rw [Nat.card_congr (selfEquivSigmaOrbits P X), Nat.card_sigma]
  have hd : 8 ∣ ∑ ω ∈ Finset.univ.erase oΩ, f ω := by
    apply Finset.dvd_sum
    intro ω hω
    have hout : ω.out ≠ o := fun h => (Finset.mem_erase.mp hω).1
      ((Quotient.out_eq' ω).symm.trans (congrArg Quotient.mk'' h))
    have hp : IsPGroup 2 P := IsPGroup.of_card hP
    obtain ⟨v, hv⟩ := hp.card_orbit ω.out
    change f ω = 2 ^ v at hv
    have hv0 : v ≠ 0 := by
      intro h
      have hcard : Fintype.card (orbit P ω.out) = 1 := by
        simpa only [f, h, pow_zero, Nat.card_eq_fintype_card] using hv
      exact hout (hfixed _ (mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard))
    have hs := hsmall ω.out hout
    change f ω ≠ 2 ∧ f ω ≠ 4 at hs
    rw [hv] at hs
    have hv3 : 3 ≤ v := by
      by_contra! h
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with h | h | h
      · exact hv0 h
      · exact hs.1 (by rw [h]; decide)
      · exact hs.2 (by rw [h]; decide)
    exact hv ▸ Nat.pow_dvd_pow 2 hv3
  have hsplit := Finset.sum_erase_add (f := f) Finset.univ (Finset.mem_univ oΩ)
  rw [hroot, ← hsum, hX] at hsplit
  have h20 : (∑ ω ∈ Finset.univ.erase oΩ, f ω) = 20 := by omega
  exact (by decide : ¬ 8 ∣ 20) (h20 ▸ hd)

/-- A self-normalizing coset stabilizer fixes only the identity coset. -/
theorem eq_one_coset_of_fixed_by_selfNormalizing
    {Q : Type*} [Group Q] [Finite Q] (P : Subgroup Q)
    (hP : Subgroup.normalizer (P : Set Q) = P) (x : Q ⧸ P)
    (hx : x ∈ MulAction.fixedPoints P (Q ⧸ P)) : x = ((1 : Q) : Q ⧸ P) := by
  let o : Q ⧸ P := (1 : Q)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Q o x
  have hbase : MulAction.stabilizer Q o = P := MulAction.stabilizer_quotient P
  have hle : P ≤ MulAction.stabilizer Q x := fun y hy =>
    MulAction.mem_stabilizer_iff.mpr (hx ⟨y, hy⟩)
  have hcard : Nat.card (MulAction.stabilizer Q x) = Nat.card P :=
    (Nat.card_congr (MulAction.stabilizerEquivStabilizer hg.symm).toEquiv.symm).trans
      (congrArg (fun T : Subgroup Q => Nat.card T) hbase)
  have hPX : P = MulAction.stabilizer Q x := Subgroup.eq_of_le_of_card_ge hle hcard.le
  have hnorm : g ∈ Subgroup.normalizer (P : Set Q) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change P.map (MulAut.conj g).toMonoidHom = P
    calc
      _ = (MulAction.stabilizer Q o).map (MulAut.conj g).toMonoidHom :=
        congrArg (fun T : Subgroup Q => T.map (MulAut.conj g).toMonoidHom) hbase.symm
      _ = MulAction.stabilizer Q (g • o) :=
        (MulAction.stabilizer_smul_eq_stabilizer_map_conj g o).symm
      _ = _ := (congrArg (MulAction.stabilizer Q) hg).trans hPX.symm
  have hgo : g • o = o := MulAction.mem_stabilizer_iff.mp
    (show g ∈ MulAction.stabilizer Q o from hbase.symm ▸ hP ▸ hnorm)
  exact hg.symm.trans hgo

/-- In the primitive coset action, the Sylow two subgroup has a suborbit
of size two or four away from the identity coset. -/
theorem exists_odd_twenty_one_sylow_two_suborbit_card_two_or_four
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (P : Sylow 2 Q)
    (hQ : Nat.card Q = 2 ^ u * 21) (hu : 5 ≤ u) (hNS : ¬ Group.IsSolvable Q)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ x : Q ⧸ P.toSubgroup, x ≠ ((1 : Q) : Q ⧸ P.toSubgroup) ∧
      (Nat.card (MulAction.orbit P.toSubgroup x) = 2 ∨
        Nat.card (MulAction.orbit P.toSubgroup x) = 4) := by
  have hTP := sylow_card_index_of_card_eq_prime_pow_mul P hQ (by decide)
  have hmax := isCoatom_sylow_two_of_nonsolvable_odd_twenty_one P hQ hu hNS hcore
  have hnormalizer : Subgroup.normalizer (P.toSubgroup : Set Q) = P.toSubgroup := by
    apply le_antisymm _ P.toSubgroup.le_normalizer
    refine (isCoatom_iff_ge_of_le.mp hmax).2 _ ?_ P.toSubgroup.le_normalizer
    intro hN
    have hbot := hcore P.toSubgroup (Subgroup.normalizer_eq_top_iff.mp hN) P.isPGroup'
    have hc : 2 ^ u = 1 := hTP.1.symm.trans (P.toSubgroup.eq_bot_iff_card.mp hbot)
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ u by omega)
    rw [pow_one, hc] at hw
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hw
  let o : Q ⧸ P.toSubgroup := (1 : Q)
  have ho : o ∈ MulAction.fixedPoints P.toSubgroup (Q ⧸ P.toSubgroup) := fun g =>
    MulAction.mem_stabilizer_iff.mp (show (g : Q) ∈ MulAction.stabilizer Q o from
      (MulAction.stabilizer_quotient P.toSubgroup).symm ▸ g.property)
  exact exists_suborbit_card_two_or_four_of_unique_fixed_point hTP.1
    (P.index_eq_card.symm.trans hTP.2) o ho
    (eq_one_coset_of_fixed_by_selfNormalizing P.toSubgroup hnormalizer)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_twenty_one_sylow_two_suborbit_card_two_or_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_twenty_one_sylow_two_suborbit_card_two_or_four
