module

public import Erdos1160.FrattiniSylowThree

/-!
# Sylow three-subgroups of the Frattini image
-/

@[expose] public section

namespace Erdos1160

/-- The order of a Sylow three-subgroup of the Frattini image divides the
three-primary part of the binary general linear group order at the generator rank. -/
theorem card_sylow_three_frattini_image_dvd_gl_three_part {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (S : Sylow 3 (frattiniQuotientMulAut P).range) :
    Nat.card S ∣ 3 ^ (Higman.glCard (Group.rank P)).factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut (P ⧸ frattini P)) :=
    Finite.of_injective (fun e : MulAut (P ⧸ frattini P) => (e : P ⧸ frattini P → P ⧸ frattini P))
      DFunLike.coe_injective
  have hcard := card_mulAut_frattini_quotient_eq_glCard hP
  have hdiv := S.toSubgroup.card_subgroup_dvd_card.trans
    (frattiniQuotientMulAut P).range.card_subgroup_dvd_card
  rw [hcard] at hdiv
  have hpos : Higman.glCard (Group.rank P) ≠ 0 := hcard ▸ Nat.card_pos.ne'
  obtain ⟨b, hb⟩ := S.isPGroup'.exists_card_eq
  rw [hb] at hdiv ⊢
  exact pow_dvd_pow 3 ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp hdiv)

/-- The three-part divisor for the Frattini image, written using the valuation of a factorial. -/
theorem card_sylow_three_frattini_image_dvd_three_pow_frattini {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (S : Sylow 3 (frattiniQuotientMulAut P).range) :
    Nat.card S ∣ 3 ^ (Group.rank P / 2 + (Group.rank P / 2).factorial.factorization 3) := by
  rw [← Higman.factorization_glCard_three]
  exact card_sylow_three_frattini_image_dvd_gl_three_part hP S

/-- For a group of order `2^a`, the order of each Sylow three-subgroup of the
Frattini image is at most `3^a`. -/
theorem card_sylow_three_frattini_image_le_three_pow {P : Type*} [Group P] [Finite P] {a : ℕ}
    (hcard : Nat.card P = 2 ^ a) (S : Sylow 3 (frattiniQuotientMulAut P).range) :
    Nat.card S ≤ 3 ^ a := by
  have hP : IsPGroup 2 P := IsPGroup.of_card hcard
  have hdiv := (frattini P).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hcard] at hdiv
  have hrank : Group.rank P ≤ a := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  exact (Nat.le_of_dvd (by positivity)
      (card_sylow_three_frattini_image_dvd_gl_three_part hP S)).trans
    (Nat.pow_le_pow_right (by decide) ((Higman.factorization_glCard_three_le _).trans hrank))

end Erdos1160

/-- info: 'Erdos1160.card_sylow_three_frattini_image_dvd_three_pow_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_frattini_image_dvd_three_pow_frattini

/-- info: 'Erdos1160.card_sylow_three_frattini_image_le_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_three_frattini_image_le_three_pow
