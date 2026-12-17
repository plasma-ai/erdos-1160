module

public import Erdos1160.BinaryFourInvolutions
public import Erdos1160.BinaryTernaryInverterBounds

/-!
# Involution counts in arbitrary binary dimension four
-/

@[expose] public section

namespace Erdos1160

/-- Transport the square-one automorphism bound to any four-dimensional
binary vector space. -/
theorem card_binary_involutions_finrank_four_le
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hd : Module.finrank (ZMod 2) V = 4) :
    Nat.card {e : V ≃ₗ[ZMod 2] V // e ^ 2 = 1} ≤ 1099 := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let e := (Module.finBasisOfFinrankEq (ZMod 2) V hd).equivFun.toAddEquiv.toMultiplicative
  let u := (binaryMulAutLinearEquiv V).symm.trans (MulAut.congr e)
  let t : {a : V ≃ₗ[ZMod 2] V // a ^ 2 = 1} ≃
      {a : MulAut (Multiplicative (Fin 4 → ZMod 2)) // a ^ 2 = 1} :=
    u.toEquiv.subtypeEquiv fun a => by
      change a ^ 2 = 1 ↔ u a ^ 2 = 1
      rw [← map_pow, ← map_one (f := u), u.injective.eq_iff]
  exact (Nat.card_congr t).trans_le card_square_one_mulAut_elementary_sixteen_le

end Erdos1160

/-- info: 'Erdos1160.card_binary_involutions_finrank_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_involutions_finrank_four_le
