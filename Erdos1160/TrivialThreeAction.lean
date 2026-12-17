module

public import Erdos1160.NormalPrime

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- A split group with a trivial three-action has a normal subgroup of order three. -/
theorem hasNormalThree_of_trivial_three_action {G : FiniteGrp.{0}} {P : Type} [Group P]
    (e : G ≃* P ⋊[1] CyclicPrime 3) : HasNormalThree G := by
  let u := e.trans SemidirectProduct.mulEquivProd
  let π : G →* P := (MonoidHom.fst P (CyclicPrime 3)).comp u.toMonoidHom
  let σ (c : CyclicPrime 3) : π.ker := ⟨u.symm (1, c), by
    rw [MonoidHom.mem_ker]
    change (u (u.symm (1, c))).1 = 1
    rw [MulEquiv.apply_symm_apply]⟩
  have hs : Function.Bijective σ := by
    constructor
    · intro c d he
      exact congrArg Prod.snd (u.symm.injective (congrArg Subtype.val he))
    · intro x
      refine ⟨(u x.val).2, Subtype.ext ?_⟩
      change u.symm (1, (u x.val).2) = x.val
      apply u.injective
      rw [MulEquiv.apply_symm_apply]
      exact Prod.ext (MonoidHom.mem_ker.mp x.property).symm rfl
  refine ⟨π.ker, inferInstance, ?_⟩
  exact (Nat.card_congr (Equiv.ofBijective σ hs).symm).trans (by simp [CyclicPrime])

/-- A split group without a normal subgroup of order three has a nontrivial action. -/
theorem three_action_ne_one_of_not_hasNormalThree {G : FiniteGrp.{0}} {P : Type} [Group P]
    (φ : CyclicPrime 3 →* MulAut P) (e : G ≃* P ⋊[φ] CyclicPrime 3)
    (hG : ¬ HasNormalThree G) : φ ≠ 1 := by
  intro h
  subst φ
  exact hG (hasNormalThree_of_trivial_three_action e)

end Erdos1160

/-- info: 'Erdos1160.three_action_ne_one_of_not_hasNormalThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.three_action_ne_one_of_not_hasNormalThree
