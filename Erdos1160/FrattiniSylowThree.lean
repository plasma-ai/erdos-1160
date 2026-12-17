module

public import Erdos1160.BinaryGLThreePart
public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniCoordinates

/-!
# Sylow three-subgroups in the Frattini action
-/

@[expose] public section

namespace Erdos1160

/-- The Frattini quotient automorphism group has the order of a binary
general linear group with one dimension per generator. -/
theorem card_mulAut_frattini_quotient_eq_glCard {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) :
    Nat.card (MulAut (P ⧸ frattini P)) = Higman.glCard (Group.rank P) := by
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let V := Fin (Group.rank P) → ZMod 2
  calc
    Nat.card (MulAut (P ⧸ frattini P)) = Nat.card (MulAut (Multiplicative V)) :=
      Nat.card_congr (MulAut.congr e).toEquiv
    _ = Nat.card (AddAut V) := Nat.card_congr AddEquiv.toMultiplicative.symm
    _ = Higman.glCard (Group.rank P) := Higman.card_addAut_eq_glCard _

/-- A Sylow three-subgroup of the automorphism group of a finite 2-group
acts faithfully on the Frattini quotient. -/
theorem frattiniQuotientMulAut_injective_on_sylow_three {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (S : Sylow 3 (MulAut P)) :
    Function.Injective ((frattiniQuotientMulAut P).domRestrict S.toSubgroup) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
  exact IsPGroup.disjoint_of_ne 2 3 (by decide) _ _
    (isPGroup_ker_frattiniQuotientMulAut P hP) S.isPGroup'

/-- The order of the Sylow three-subgroup divides the three-primary part
of the binary general linear group order at the generator rank. -/
theorem card_sylow_three_mulAut_dvd_gl_three_part {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (S : Sylow 3 (MulAut P)) :
    Nat.card S ∣ 3 ^ (Higman.glCard (Group.rank P)).factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (MulAut (P ⧸ frattini P)) :=
    Finite.of_injective (fun e : MulAut (P ⧸ frattini P) => (e : P ⧸ frattini P → P ⧸ frattini P))
      DFunLike.coe_injective
  have hcard := card_mulAut_frattini_quotient_eq_glCard hP
  have hdiv := Subgroup.card_dvd_of_injective _
    (frattiniQuotientMulAut_injective_on_sylow_three hP S)
  rw [hcard] at hdiv
  have hpos : Higman.glCard (Group.rank P) ≠ 0 := hcard ▸ Nat.card_pos.ne'
  obtain ⟨b, hb⟩ := S.isPGroup'.exists_card_eq
  rw [hb] at hdiv ⊢
  exact pow_dvd_pow 3 ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp hdiv)

/-- The three-part divisor at the generator rank, written using the valuation of a factorial. -/
theorem card_sylow_three_mulAut_dvd_three_pow_frattini {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (S : Sylow 3 (MulAut P)) :
    Nat.card S ∣ 3 ^ (Group.rank P / 2 + (Group.rank P / 2).factorial.factorization 3) := by
  rw [← Higman.factorization_glCard_three]
  exact card_sylow_three_mulAut_dvd_gl_three_part hP S

/-- For a group of order `2^a`, the order of each Sylow three-subgroup of
its automorphism group is at most `3^a`. -/
theorem card_sylow_three_mulAut_le_three_pow {P : Type*} [Group P] [Finite P] {a : ℕ}
    (hcard : Nat.card P = 2 ^ a) (S : Sylow 3 (MulAut P)) : Nat.card S ≤ 3 ^ a := by
  have hP : IsPGroup 2 P := IsPGroup.of_card hcard
  have hdiv := (frattini P).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hcard] at hdiv
  have hrank : Group.rank P ≤ a := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  exact (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_gl_three_part hP S)).trans
    (Nat.pow_le_pow_right (by decide) ((Higman.factorization_glCard_three_le _).trans hrank))

end Erdos1160

/-- info: 'Erdos1160.card_sylow_three_mulAut_dvd_gl_three_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_mulAut_dvd_gl_three_part

/-- info: 'Erdos1160.card_sylow_three_mulAut_dvd_three_pow_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_mulAut_dvd_three_pow_frattini

/-- info: 'Erdos1160.card_sylow_three_mulAut_le_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_mulAut_le_three_pow
