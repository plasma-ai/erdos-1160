module

public import Erdos1160.DihedralExtensionCount
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.OrderEight
public import Erdos1160.OrderEightAutomorphismCount

/-!
# Frattini rotation restrictions in the four-fixed rank-five case

The order-eight Frattini subgroup has more elements than the whole
rotation-fixed set. The restricted rotation therefore has order three.
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

/-- A cubic automorphism whose fixed set has smaller order than the Frattini
subgroup restricts to an automorphism of order three on that subgroup. -/
theorem orderOf_frattini_restriction_eq_three_of_card_fixed_lt {N : Type*}
    [Group N] [Finite N] (a : MulAut N) (ha : a ^ 3 = 1)
    (hfix : Nat.card {x : N // a x = x} < Nat.card (frattini N)) :
    orderOf (MulAut.characteristic (frattini N) a) = 3 := by
  let f := MulAut.characteristic (frattini N)
  have hcube : f a ^ 3 = 1 := by rw [← map_pow, ha, map_one]
  have hne : f a ≠ 1 := by
    intro he
    have h (x : frattini N) : a x = x := by
      have hx : f a x = x := by rw [he]; rfl
      exact congrArg Subtype.val hx
    let e (x : frattini N) : {x : N // a x = x} := ⟨x, h x⟩
    have he' : Function.Injective e := fun x y hxy =>
      Subtype.ext (congrArg (fun z : {x : N // a x = x} => z.val) hxy)
    exact (not_le_of_gt hfix) (Nat.card_le_card_of_injective e he')
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime hcube hne

/-- An order-256 group of rank five has an order-eight Frattini subgroup. -/
theorem card_frattini_order256_rank_five {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 256) (hr : Group.rank N = 5) : Nat.card (frattini N) = 8 := by
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have h := (frattini N).card_eq_card_quotient_mul_card_subgroup
  rw [hN, card_frattini_quotient_two_pow_rank hp, hr] at h
  omega

private theorem three_dvd_card_mulAut_of_equiv_of_order_three {N M : Type*}
    [Group N] [Finite N] [Group M] [Finite M]
    (e : N ≃* M) (a : MulAut N) (ha : orderOf a = 3) :
    3 ∣ Nat.card (MulAut M) := by
  rw [← Nat.card_congr (MulAut.congr e).toEquiv, ← ha]
  exact orderOf_dvd_natCard a

/-- For rank five and exactly four rotation-fixed points, only the
elementary abelian and quaternion order-eight Frattini models can occur. -/
theorem order256_rank_five_four_fixed_frattini_elementary_or_quaternion
    {N E : Type} [Group N] [Finite N] [Group E]
    (hN : Nat.card N = 256) (hr : Group.rank N = 5)
    {S : GroupExtension N E (DihedralGroup 3)} (d : S.DihedralLifts)
    (hF : Nat.card {x : N // S.conjAct d.rotation x = x} = 4) :
    Nonempty (frattini N ≃* Multiplicative (Fin 3 → ZMod 2)) ∨
      Nonempty (frattini N ≃* QuaternionGroup 2) := by
  have hc := card_frattini_order256_rank_five hN hr
  let a := S.conjAct d.rotation
  have ha : a ^ 3 = 1 := by
    change S.conjAct d.rotation ^ 3 = 1
    rw [← map_pow, d.rotation_cube, map_one]
  let b := MulAut.characteristic (frattini N) a
  have hb : orderOf b = 3 :=
    orderOf_frattini_restriction_eq_three_of_card_fixed_lt a ha (by rw [hF, hc]; decide)
  rcases order_eight_models (frattini N) hc with e | e | e | e | e
  · obtain ⟨e⟩ := e
    exact (three_not_dvd_card_mulAut_cyclic_eight
      (three_dvd_card_mulAut_of_equiv_of_order_three e b hb)).elim
  · obtain ⟨e⟩ := e
    exact (three_not_dvd_card_mulAut_cyclic_four_times_two
      (three_dvd_card_mulAut_of_equiv_of_order_three e b hb)).elim
  · exact Or.inl e
  · obtain ⟨e⟩ := e
    exact (three_not_dvd_card_mulAut_dihedral_four
      (three_dvd_card_mulAut_of_equiv_of_order_three e b hb)).elim
  · exact Or.inr e

end Erdos1160

/-- info: 'Erdos1160.order256_rank_five_four_fixed_frattini_elementary_or_quaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_four_fixed_frattini_elementary_or_quaternion
