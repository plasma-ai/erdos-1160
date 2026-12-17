module

public import Erdos1160.OrderEightPrimeActions
public import Erdos1160.SmallPrimeNormalTwo

/-!
# Odd prime actions on small binary Frattini quotients

The kernel of the Frattini action is a two-group, so the odd part of the
automorphism order divides the order of the binary linear group.
-/

@[expose] public section

namespace Erdos1160

/-- An odd prime power dividing the automorphism order also divides the
linear group order at the rank of a two-group. -/
theorem odd_prime_pow_dvd_glCard_of_dvd_mulAut {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ^ t ∣ Nat.card (MulAut P)) : p ^ t ∣ Higman.glCard (Group.rank P) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let S : Sylow p (MulAut P) := default
  exact ((S.pow_dvd_card_of_pow_dvd_card h).trans
    (card_sylow_mulAut_dvd_gl_prime_part hp2 hP S)).trans (Nat.ordProj_dvd _ p)

private theorem rank_le_of_two_pow_card {P : Type*} [Group P] [Finite P]
    {a : ℕ} (hP : Nat.card P = 2 ^ a) : Group.rank P ≤ a := by
  have hdiv := (frattini P).card_quotient_dvd_card
  rw [card_frattini_quotient_two_pow_rank (IsPGroup.of_card hP), hP] at hdiv
  exact (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv

/-- No order-five automorphism acts on a group of order eight. -/
theorem five_not_dvd_card_mulAut_order_eight {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 8) : ¬ 5 ∣ Nat.card (MulAut P) := by
  intro h
  have hrank := rank_le_of_two_pow_card (show Nat.card P = 2 ^ 3 from hP)
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card (n := 3) hP)
    Nat.prime_five (by decide) (t := 1) (by simpa only [pow_one] using h)
  generalize hr : Group.rank P = d at hdiv hrank
  interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

/-- The automorphism group of a group of order thirty-two has no second
factor of five or seven. -/
theorem prime_sq_not_dvd_card_mulAut_order_thirty_two {P : Type*} [Group P] [Finite P]
    {p : ℕ} (hp : p = 5 ∨ p = 7) (hP : Nat.card P = 32) :
    ¬ p ^ 2 ∣ Nat.card (MulAut P) := by
  intro h
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card (n := 5) hP)
    hprime (by omega) h
  have hRank := rank_le_of_two_pow_card (show Nat.card P = 2 ^ 5 from hP)
  generalize hr : Group.rank P = d at hdiv hRank
  rcases hp with rfl | rfl <;> interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

/-- At most two actions per kernel class are needed in the normal Sylow two
branch at orders 160 and 224. -/
theorem normal_sylow_two_thirty_two_prime_classes_le {p : ℕ} (hp : p = 5 ∨ p = 7) :
    gWith HasNormalSylowTwo (p * 32) ≤ 2 * g 32 := by
  let : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> decide⟩
  apply normal_sylow_two_prime_classes_le_of_representatives p 5 2 (by omega)
  intro P hP
  let C := Multiplicative (ZMod p)
  have hC : Nat.card C = p := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives hC
    (prime_sq_not_dvd_card_mulAut_order_thirty_two hp hP)
  exact ⟨Bool, inferInstance, (fun b => if b then ψ else 1), by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool], hψ⟩

/--
info: 'Erdos1160.normal_sylow_two_thirty_two_prime_classes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normal_sylow_two_thirty_two_prime_classes_le

end Erdos1160
