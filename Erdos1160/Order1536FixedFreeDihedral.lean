module

public import Erdos1160.DihedralFixedSquare
public import Erdos1160.FixedFreeDihedralActions
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.FrattiniFixedPointLifts
public import Erdos1160.OrderFortyEightNormalThree

import all Erdos1160.DihedralExtensionCount

/-!
# Fixed-point-free dihedral rotations at order 1536

If the rotation fixes only the identity in the kernel, the reflection
square vanishes and the dihedral extension splits.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- A normalized dihedral extension with fixed-point-free rotation splits. -/
theorem exists_dihedral_splitting_of_fixed_free_rotation {N G : Type*} [Group N] [Group G]
    {S : GroupExtension N G (DihedralGroup 3)} (d : S.DihedralLifts)
    (hf : ∀ x : N, S.conjAct d.rotation x = x → x = 1) :
    ∃ j : S.Splitting, j (.r 1) = d.rotation ∧ j (.sr 0) = d.reflection := by
  have hs : d.square = 1 := hf d.square d.rotation_fixes_square
  have hfactor (q r : DihedralGroup 3) : d.factor q r = 1 := by
    cases q <;> cases r <;> simp only [DihedralLifts.factor, hs]
  let j : S.Splitting :=
    ⟨{ toFun := d.toSection
       map_one' := d.section_one
       map_mul' q r := by rw [d.mul_section, hfactor, map_one, one_mul] },
      d.toSection.rightInverse_rightHom⟩
  refine ⟨j, ?_, ?_⟩
  · change d.rotation ^ (1 : ZMod 3).val = d.rotation
    rw [show (1 : ZMod 3).val = 1 by decide, pow_one]
  · change d.toSection (.sr 0) = _
    simp

/-- The dihedral branch with abelian order-256 kernel and fixed-point-free rotation. -/
def HasAbelianFixedFreeDihedralCore1536 (G : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 256 ∧ IsMulCommutative K ∧
    ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      ∀ x : K, S.conjAct d.rotation x = x → x = 1

/-- The reflection fixed subgroup has order sixteen and determines the class
of an abelian-kernel fixed-point-free dihedral extension at order 1536. -/
theorem gWith_order1536_abelian_fixed_free_dihedral_le :
    gWith HasAbelianFixedFreeDihedralCore1536 1536 ≤ 14 := by
  classical
  let X := classesWith HasAbelianFixedFreeDihedralCore1536 1536
  let Y := cls '' {A : FiniteGrp.{0} | Nat.card A = 16}
  let : Finite Y := (classes_finite 16).to_subtype
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, HasAbelianFixedFreeDihedralCore1536 G ∧
      cls G = x.val := by
    obtain ⟨G, ⟨_, hG⟩, he⟩ := x.property
    exact ⟨G, hG, he⟩
  choose G hG hcls using hrep
  have hdata (x : X) : ∃ K : FiniteGrp.{0}, Nat.card K = 256 ∧ IsMulCommutative K ∧
      ∃ ψ : DihedralGroup 3 →* MulAut K,
        (∀ k : K, ψ (.r 1) k = k → k = 1) ∧ Nonempty (G x ≃* K ⋊[ψ] DihedralGroup 3) := by
    obtain ⟨K, hK, hcomm, S, d, hf⟩ := hG x
    obtain ⟨j, hj, _⟩ := exists_dihedral_splitting_of_fixed_free_rotation d hf
    refine ⟨K, hK, hcomm, j.conjAct, fun k hk => hf k ?_, ⟨j.semidirectProductMulEquiv.symm⟩⟩
    change S.conjAct (j (.r 1)) k = k at hk
    rwa [hj] at hk
  choose K hK hcomm ψ hf hiso using hdata
  let C (x : X) : CommGroup (K x) :=
    { (inferInstance : Group (K x)) with mul_comm := (hcomm x).is_comm.comm }
  let F (x : X) : FiniteGrp.{0} := by
    let : CommGroup (K x) := C x
    exact FiniteGrp.of (involutionFixedSubgroup (ψ x (.sr 0)))
  have hF (x : X) : Nat.card (F x) = 16 := by
    let : CommGroup (K x) := C x
    apply Nat.pow_left_injective (n := 2) (by decide)
    change Nat.card (involutionFixedSubgroup (ψ x (.sr 0))) ^ 2 = 256
    rw [pow_two, ← Nat.card_prod]
    exact (Nat.card_congr (fixedFreeDihedralCoordinates (ψ x) (hf x)).toEquiv).trans (hK x)
  let code (x : X) : Y := ⟨cls (F x), ⟨F x, hF x, rfl⟩⟩
  have hi : Function.Injective code := by
    intro x y h
    let : CommGroup (K x) := C x
    let : CommGroup (K y) := C y
    obtain ⟨e⟩ := (cls_eq_iff (F x) (F y)).mp (congrArg Subtype.val h)
    obtain ⟨v⟩ := nonempty_mulEquiv_of_reflection_fixed_mulEquiv
      (ψ x) (ψ y) (hf x) (hf y) e
    obtain ⟨u⟩ := hiso x
    obtain ⟨w⟩ := hiso y
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff (G x) (G y)).mpr ⟨u.trans (v.trans w.symm)⟩).trans
      (hcls y))
  change Nat.card X ≤ 14
  exact (Nat.card_le_card_of_injective code hi).trans g_sixteen_le_fourteen

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_abelian_fixed_free_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_abelian_fixed_free_dihedral_le
