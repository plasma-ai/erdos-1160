module

public import Erdos1160.QuaternionFrattiniImage

/-!
# Excluding quaternion Frattini subgroups of finite 2-groups
-/

@[expose] public section

namespace Erdos1160

private def quaternionRotationFunction : QuaternionGroup 2 → QuaternionGroup 2
  | .a i => (QuaternionGroup.xa 0) ^ i.val
  | .xa i => (QuaternionGroup.xa 3) * (QuaternionGroup.xa 0) ^ i.val

private def quaternionRotationHom : QuaternionGroup 2 →* QuaternionGroup 2 where
  toFun := quaternionRotationFunction
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private theorem quaternionRotation_apply_cube :
    ∀ x : QuaternionGroup 2, quaternionRotationFunction
      (quaternionRotationFunction (quaternionRotationFunction x)) = x := by
  decide +kernel

private noncomputable def quaternionRotation : MulAut (QuaternionGroup 2) :=
  MulEquiv.ofBijective quaternionRotationHom
    ⟨(show Function.LeftInverse
        (quaternionRotationFunction ∘ quaternionRotationFunction) quaternionRotationHom from
          quaternionRotation_apply_cube).injective,
      fun x => ⟨quaternionRotationFunction (quaternionRotationFunction x),
        quaternionRotation_apply_cube x⟩⟩

/-- The quaternion group has an automorphism cycling its three quaternion axes. -/
theorem three_dvd_card_mulAut_quaternion_two : 3 ∣ Nat.card (MulAut (QuaternionGroup 2)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : quaternionRotation ^ 3 = 1 := by
    apply MulEquiv.ext
    exact quaternionRotation_apply_cube
  have hne : quaternionRotation ≠ 1 := by
    intro h
    have he := DFunLike.congr_fun h (QuaternionGroup.a 1)
    exact (by decide +kernel : quaternionRotationFunction (QuaternionGroup.a 1) ≠
      QuaternionGroup.a 1) he
  exact (orderOf_eq_prime hc hne) ▸ orderOf_dvd_natCard quaternionRotation

/-- The Frattini subgroup of a finite 2-group is never quaternion of order eight. -/
theorem frattini_not_quaternion_of_isPGroup_two {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) : ¬ Nonempty (QuaternionGroup 2 ≃* frattini G) := by
  rintro ⟨e⟩
  have h3 : 3 ∣ Nat.card (MulAut (frattini G)) := by
    rw [← Nat.card_congr (MulAut.congr e).toEquiv]
    exact three_dvd_card_mulAut_quaternion_two
  exact frattini_not_quaternion_of_three_dvd_mulAut hG h3 ⟨e⟩

end Erdos1160

/-- info: 'Erdos1160.frattini_not_quaternion_of_isPGroup_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_not_quaternion_of_isPGroup_two
