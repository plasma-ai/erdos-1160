module

public import Erdos1160.SolvableGLTwoUpper
public import Erdos1160.SolvableSylowNormalizerTransfer

/-!
# Normal defining-prime Sylow subgroups in solvable subgroups of GL₂
-/

@[expose] public section

namespace Erdos1160

/-- The Sylow p-subgroups of a solvable subgroup of GL₂ over the prime
field of order p ≥ 5 are normal. -/
theorem sylow_normal_of_solvable_gl_two {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) [Group.IsSolvable H]
    (T : Sylow p H) : T.toSubgroup.Normal := by
  let f := upperTransvectionHom (ZMod p)
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (upperTransvectionHom_injective _),
      f.rangeRestrict_surjective⟩
  have hcard : Nat.card f.range = p := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  apply sylow_normal_of_solvable_gl_two_normalizer_condition f.range hcard _ H T
  intro K hK hU
  let : Group.IsSolvable K := hK
  exact solvable_subgroup_le_normalizer_of_upper K hp5 hU

end Erdos1160

/-- info: 'Erdos1160.sylow_normal_of_solvable_gl_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_normal_of_solvable_gl_two
