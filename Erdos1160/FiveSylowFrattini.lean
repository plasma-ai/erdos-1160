module

public import Erdos1160.FiveSylowLinear
public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniCoordinates
import Erdos1160.HigmanLinearAutOrder

/-!
# Sylow 5-subgroups of automorphism groups of 2-groups

The map from automorphisms to the Frattini action restricts injectively
to a Sylow 5-subgroup. Binary coordinates give a linear group bound for
the image.
-/

@[expose] public section

namespace Erdos1160

local instance fiveSylowFrattiniPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance fiveSylowFrattiniPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem card_mulAut_frattini_eq_card_generalLinearGroup {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) :
    Nat.card (MulAut (P ⧸ frattini P)) =
      Nat.card (Matrix.GeneralLinearGroup (Fin (Group.rank P)) (ZMod 2)) := by
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let V := Fin (Group.rank P) → ZMod 2
  let eA : MulAut (P ⧸ frattini P) ≃ MulAut (Multiplicative V) :=
    { toFun := fun f => e.symm.trans (f.trans e)
      invFun := fun f => e.trans (f.trans e.symm)
      left_inv := fun f => MulEquiv.ext fun x => by simp
      right_inv := fun f => MulEquiv.ext fun x => by simp }
  calc
    _ = Nat.card (AddAut V) := Nat.card_congr (eA.trans AddEquiv.toMultiplicative.symm)
    _ = Higman.glCard (Group.rank P) := Higman.card_addAut_eq_glCard _
    _ = _ := by rw [Matrix.card_GL_field (𝔽 := ZMod 2), ZMod.card, Higman.glCard]

/-- The order of a Sylow 5-subgroup of the automorphism group of a finite
2-group of rank `d` is at most `2 ^ (3 * (d / 4))`. -/
theorem card_sylow_five_mulAut_of_isPGroup_two_le {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (S : Sylow 5 (MulAut P)) :
    Nat.card S ≤ 2 ^ (3 * (Group.rank P / 4)) := by
  let : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let Q := P ⧸ frattini P
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun a : MulAut Q => (a : Q → Q)) DFunLike.coe_injective
  let f := frattiniQuotientMulAut P
  obtain ⟨R, hR⟩ := (S.isPGroup'.map f).exists_le_sylow
  let g : S →* R := (f.comp (S : Subgroup (MulAut P)).subtype).codRestrict R
    (fun s => hR (Subgroup.mem_map_of_mem f s.property))
  have hdis : Disjoint (S : Subgroup (MulAut P)) f.ker :=
    S.isPGroup'.disjoint_of_coprime (isPGroup_ker_frattiniQuotientMulAut P hP) (by decide)
  have hginj : Function.Injective g := by
    apply g.ker_eq_bot_iff.mp
    apply bot_unique
    intro a ha
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    have haf : (a : MulAut P) ∈ f.ker :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
    exact Subgroup.disjoint_def.mp hdis a.property haf
  calc
    Nat.card S ≤ Nat.card R := Nat.card_le_card_of_injective g hginj
    _ = Nat.card (default : Sylow 5 (Matrix.GeneralLinearGroup (Fin (Group.rank P)) (ZMod 2))) := by
      rw [R.card_eq_multiplicity, (default : Sylow 5
        (Matrix.GeneralLinearGroup (Fin (Group.rank P)) (ZMod 2))).card_eq_multiplicity,
        card_mulAut_frattini_eq_card_generalLinearGroup hP]
    _ ≤ _ := card_sylow_five_binary_generalLinearGroup_le _

end Erdos1160

/-- info: 'Erdos1160.card_sylow_five_mulAut_of_isPGroup_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_five_mulAut_of_isPGroup_two_le
