module

public import Erdos1160.BinaryGLPrimePart
public import Erdos1160.FrattiniSylowThree
public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.PrimeActionConjugacy
public import Erdos1160.PrimeSubgroupCount
public import Erdos1160.Reduction

/-!
# Normal Sylow two counts for odd parts five, seven, eleven, and thirteen
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

private theorem smallPrime_spec {p : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    p.Prime ∧ p ≠ 2 ∧ p ≤ 2 ^ 4 ∧ 2 ≤ Nat.log 2 p := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- The order of an odd Sylow subgroup of the automorphism group of a
finite 2-group divides the corresponding part of the binary linear group order. -/
theorem card_sylow_mulAut_dvd_gl_prime_part {P : Type*} [Group P] [Finite P] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup 2 P) (S : Sylow p (MulAut P)) :
    Nat.card S ∣ p ^ (Higman.glCard (Group.rank P)).factorization p := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (MulAut (P ⧸ frattini P)) :=
    Finite.of_injective (fun e : MulAut (P ⧸ frattini P) => (e : P ⧸ frattini P → P ⧸ frattini P))
      DFunLike.coe_injective
  have hcard := card_mulAut_frattini_quotient_eq_glCard hP
  have hinj : Function.Injective ((frattiniQuotientMulAut P).domRestrict S.toSubgroup) := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact IsPGroup.disjoint_of_ne 2 p hp2.symm _ _
      (isPGroup_ker_frattiniQuotientMulAut P hP) S.isPGroup'
  have hdiv := Subgroup.card_dvd_of_injective _ hinj
  rw [hcard] at hdiv
  have hpos : Higman.glCard (Group.rank P) ≠ 0 := hcard ▸ Nat.card_pos.ne'
  obtain ⟨b, hb⟩ := S.isPGroup'.exists_card_eq
  rw [hb] at hdiv ⊢
  have hp : p.Prime := Fact.out
  exact pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hpos).mp hdiv)

/-- For the four small odd primes above three, the Sylow automorphism order
is at most the square of the order of the underlying 2-group. -/
theorem card_sylow_small_prime_mulAut_le_four_pow {P : Type*} [Group P] [Finite P] {p a : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) (hcard : Nat.card P = 2 ^ a)
    (S : Sylow p (MulAut P)) : Nat.card S ≤ 4 ^ a := by
  obtain ⟨hp', hp2, hple, _⟩ := smallPrime_spec hp
  let : Fact (p.Prime) := ⟨hp'⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 P := IsPGroup.of_card hcard
  have hdiv := (frattini P).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank hP, hcard] at hdiv
  have hd : Group.rank P ≤ a := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  have hv := (Higman.factorization_glCard_small_prime_le hp (Group.rank P)).trans
    (Nat.div_le_div_right hd)
  calc
    _ ≤ p ^ (Higman.glCard (Group.rank P)).factorization p :=
      Nat.le_of_dvd (pow_pos hp'.pos _) (card_sylow_mulAut_dvd_gl_prime_part hp2 hP S)
    _ ≤ p ^ (a / 2) := Nat.pow_le_pow_right hp'.pos hv
    _ ≤ (2 ^ 4) ^ (a / 2) := Nat.pow_le_pow_left hple _
    _ = 4 ^ (2 * (a / 2)) := by rw [pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Groups with a normal Sylow 2-subgroup and small prime odd part admit at
most `4^a` representatives of actions per isomorphism class of 2-kernel. -/
theorem normal_sylow_two_small_prime_classes_le {p a : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    gWith HasNormalSylowTwo (p * 2 ^ a) ≤ 4 ^ a * g (2 ^ a) := by
  obtain ⟨hp', hp2, _⟩ := smallPrime_spec hp
  let : Fact (p.Prime) := ⟨hp'⟩
  apply normal_sylow_two_prime_classes_le_of_representatives p a (4 ^ a) hp2
  intro P hP
  let S : Sylow p (MulAut P) := default
  have hs := card_sylow_small_prime_mulAut_le_four_pow hp hP S
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P))
    DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod p)
  have hC : Nat.card C = p := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = p}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := prime_subgroups_card_bound (G := S.toSubgroup) (p := p)
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = p} + 1 by
    exact Finite.card_option]
  have hmul := Nat.mul_le_mul_right (Nat.card {H : Subgroup S.toSubgroup // Nat.card H = p})
    (show 1 ≤ p - 1 by have := hp'.two_le; omega)
  rw [one_mul] at hmul
  exact ((Nat.add_le_add_right hmul 1).trans hcount).trans hs

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_small_prime_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_small_prime_classes_le
