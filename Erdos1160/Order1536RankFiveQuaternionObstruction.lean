module

public import Erdos1160.Order1536RankFiveFrattiniRotation
public import Erdos1160.QuaternionFrattiniImage

/-!
# Excluding the quaternion Frattini model for four fixed points

The rotation acts nontrivially on a quaternion Frattini subgroup. Its
automorphism group then has a factor of three in its order, and the
Frattini image obstruction rules out the model.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- An order-256 kernel with exactly four rotation-fixed points cannot
have quaternion Frattini subgroup. -/
theorem not_quaternion_frattini_of_order256_four_fixed_rotation
    {N E : Type*} [Group N] [Finite N] [Group E] (hN : Nat.card N = 256)
    {S : GroupExtension N E (DihedralGroup 3)} (d : S.DihedralLifts)
    (hF : Nat.card {x : N // S.conjAct d.rotation x = x} = 4) :
    ¬ Nonempty (frattini N ≃* QuaternionGroup 2) := by
  rintro ⟨e⟩
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hc : Nat.card (frattini N) = 8 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  let a := S.conjAct d.rotation
  have ha : a ^ 3 = 1 := by
    change S.conjAct d.rotation ^ 3 = 1
    rw [← map_pow, d.rotation_cube, map_one]
  let b := MulAut.characteristic (frattini N) a
  have hb : orderOf b = 3 :=
    orderOf_frattini_restriction_eq_three_of_card_fixed_lt a ha (by rw [hF, hc]; decide)
  have hthree : 3 ∣ Nat.card (MulAut (frattini N)) := hb ▸ orderOf_dvd_natCard b
  exact frattini_not_quaternion_of_three_dvd_mulAut hp hthree ⟨e.symm⟩

/-- The Frattini subgroup is elementary abelian in the four-fixed rank-five branch. -/
theorem order256_rank_five_four_fixed_frattini_elementary
    {N E : Type} [Group N] [Finite N] [Group E]
    (hN : Nat.card N = 256) (hr : Group.rank N = 5)
    {S : GroupExtension N E (DihedralGroup 3)} (d : S.DihedralLifts)
    (hF : Nat.card {x : N // S.conjAct d.rotation x = x} = 4) :
    Nonempty (frattini N ≃* Multiplicative (Fin 3 → ZMod 2)) :=
  (order256_rank_five_four_fixed_frattini_elementary_or_quaternion hN hr d hF).resolve_right
    (not_quaternion_frattini_of_order256_four_fixed_rotation hN d hF)

/-- There are no dihedral classes with four rotation-fixed elements on an
order-256 kernel whose Frattini subgroup is quaternion. -/
theorem gWith_order1536_four_fixed_quaternion_frattini_eq_zero :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      Nonempty (frattini N ≃* QuaternionGroup 2) ∧
      ∃ (S : GroupExtension N E (DihedralGroup 3)) (d : S.DihedralLifts),
        Nat.card {x : N // S.conjAct d.rotation x = x} = 4) 1536 = 0 := by
  let P (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    Nonempty (frattini N ≃* QuaternionGroup 2) ∧
    ∃ (S : GroupExtension N E (DihedralGroup 3)) (d : S.DihedralLifts),
      Nat.card {x : N // S.conjAct d.rotation x = x} = 4
  change gWith P 1536 = 0
  have hempty : {E : FiniteGrp.{0} | Nat.card E = 1536 ∧ P E} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro E ⟨_, N, hN, hQ, S, d, hF⟩
    exact not_quaternion_frattini_of_order256_four_fixed_rotation hN d hF hQ
  rw [gWith, hempty, Set.image_empty, Set.ncard_empty]

end Erdos1160

/-- info: 'Erdos1160.order256_rank_five_four_fixed_frattini_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_four_fixed_frattini_elementary

/-- info: 'Erdos1160.gWith_order1536_four_fixed_quaternion_frattini_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_four_fixed_quaternion_frattini_eq_zero
