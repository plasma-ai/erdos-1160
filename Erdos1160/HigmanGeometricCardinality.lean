module

public import Erdos1160.ExponentTwoLayerBranching
public import Erdos1160.HigmanGaussianProduct

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The order of the binary general linear group is at least a quarter of all matrices. -/
theorem pow_sq_le_four_mul_glCard (d : ℕ) : 2 ^ (d * d) ≤ 4 * glCard d := by
  let V := Fin d → ZMod 2
  let e : (V ≃ₗ[ZMod 2] V) ≃ AddAut V :=
    { toFun := LinearEquiv.toAddEquiv
      invFun := fun f => { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap 2).map_smul }
      left_inv := fun f => LinearEquiv.ext fun _ => rfl
      right_inv := fun f => AddEquiv.ext fun _ => rfl }
  have h := pow_sq_le_four_mul_card_binaryLinearAut d
  rwa [Nat.card_congr e, card_addAut_eq_glCard] at h

/-- The number of subspaces is at most four times the leading binary power. -/
theorem gaussCard_le_four_pow (n m : ℕ) : gaussCard n m ≤ 4 * 2 ^ (m * (n - m)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hm : m ≤ n
  · let V := Fin n → ZMod 2
    have hd : Module.finrank (ZMod 2) V = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    let e (S : DimSubspace V m) : {W : Submodule (ZMod 2) V //
        Module.finrank (ZMod 2) (V ⧸ W) = n - m} := ⟨S.val, by
      have h := S.val.finrank_quotient_add_finrank
      rw [S.property, hd] at h
      omega⟩
    have hi : Function.Injective e := fun _ _ h => Subtype.ext
      (congrArg (fun W : {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ W) = n - m} => W.val) h)
    let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
      (fun S : Submodule (ZMod 2) V => (S : Set V)) SetLike.coe_injective
    have h := (Nat.card_le_card_of_injective e hi).trans (card_binaryCodimension_le_four_mul_pow (V := V) (n - m))
    rwa [hd, Nat.sub_sub_self hm, Nat.mul_comm (n - m) m] at h
  · rw [gaussCard_eq_zero_of_lt (lt_of_not_ge hm)]
    exact Nat.zero_le _

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gaussCard_le_four_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gaussCard_le_four_pow
