module

public import Erdos1160.Order1536SixteenFixedCyclicFrattini
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

/-!
# Sixteen rotation-fixed elements with central cyclic Frattini subgroup

A cyclic order-four central first layer has second binary layer of order two.
The corresponding normalized class count at rank six gives 448 kernel classes.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem card_exponentTwoLayer_central_cyclic_four {N : Type*} [Group N] [Finite N]
    {H : Subgroup N} (hH : H ≤ center N) (u : H ≃* Multiplicative (ZMod 4)) :
    Nat.card (exponentTwoLayer H) = 2 := by
  let sq : H →* N :=
    { toFun := fun x => (x : N) ^ 2
      map_one' := by simp
      map_mul' := fun x y => by
        have h : Commute (x : N) (y : N) :=
          (mem_center_iff.mp (hH y.property)) x
        exact h.mul_pow 2 }
  have hcomm : ⁅H, (⊤ : Subgroup N)⁆ = ⊥ := by
    apply bot_unique
    refine commutator_le.mpr fun x hx y _ => ?_
    have h : Commute x y := ((mem_center_iff.mp (hH hx)) y : Commute y x).symm
    exact mem_bot.mpr h.commutator_eq
  have hset : (fun x : N => x ^ 2) '' (H : Set N) = (sq.range : Set N) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
  let : sq.range.Normal := normal_of_le_center (by
    rintro _ ⟨y, rfl⟩
    exact (center N).pow_mem (hH y.property) 2)
  rw [exponentTwoLayer, hcomm, bot_sup_eq, hset, normalClosure_eq_self]
  let e : sq.ker ≃ {x : Multiplicative (ZMod 4) // x ^ 2 = 1} :=
    u.toEquiv.subtypeEquiv fun x => by
      change (x : N) ^ 2 = 1 ↔ u x ^ 2 = 1
      rw [← map_pow, ← map_one u, u.injective.eq_iff]
      change ((x ^ 2 : H) : N) = ((1 : H) : N) ↔ x ^ 2 = 1
      exact Subtype.val_injective.eq_iff
  let : Fintype (Multiplicative (ZMod 4)) := inferInstanceAs (Fintype (ZMod 4))
  let : DecidableEq (Multiplicative (ZMod 4)) := inferInstanceAs (DecidableEq (ZMod 4))
  have hker : Nat.card sq.ker = 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide +kernel
  have hcard := card_ker_mul_card_range sq
  rw [hker, Nat.card_congr u.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard
  omega

/-- The number of order-256 rank-six kernels with central cyclic Frattini
subgroup of order four is at most 448. -/
theorem gWith_order256_rank_six_central_cyclic_frattini_le :
    gWith (fun N => Group.rank N = 6 ∧ frattini N ≤ center N ∧
      Nonempty (frattini N ≃* Multiplicative (ZMod 4))) 256 ≤ 448 := by
  have h := Higman.gWith_le_of_order_cover (n := 256)
    (P := fun N : FiniteGrp.{0} => Group.rank N = 6 ∧ frattini N ≤ center N ∧
      Nonempty (frattini N ≃* Multiplicative (ZMod 4)))
    (Q := fun N => Group.rank N = 6 ∧ HasCentralSquaresOfThirdLayerOrder 1 N) (by
      rintro N hN ⟨hr, hc, ⟨u⟩⟩
      have hp := IsPGroup.of_card (p := 2) (n := 8) hN
      refine ⟨hr, ?_⟩
      unfold HasCentralSquaresOfThirdLayerOrder
      rw [exponentTwoLayer_top_eq_frattini hp]
      exact ⟨hc, card_exponentTwoLayer_central_cyclic_four hc u⟩)
  exact h.trans (rank_centralSquares_thirdLayerTwo_classes_le 6 2)

/-- Central cyclic Frattini kernels of rank six contribute a weighted
448 classes at the fixed-count-sixteen dihedral stratum. -/
theorem gWith_order1536_sixteen_fixed_central_cyclic_rank_six_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      (Group.rank N = 6 ∧ frattini N ≤ center N ∧
        Nonempty (frattini N ≃* Multiplicative (ZMod 4))) ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ 825753600 := by
  have h := gWith_by_restricted_kernel_le
    (fun N => Group.rank N = 6 ∧ frattini N ≤ center N ∧
      Nonempty (frattini N ≃* Multiplicative (ZMod 4)))
    (fun N E => HasExactFixedDihedralRotation N 16 E) 256 1536 1843200
    (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h)
    (fun N hN ⟨hr, _, ⟨u⟩⟩ => gWith_sixteen_fixed_cyclic_frattini_rank_six_kernel_le N hN hr u)
  exact h.trans (Nat.mul_le_mul_right _ gWith_order256_rank_six_central_cyclic_frattini_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_central_cyclic_rank_six_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_central_cyclic_rank_six_le
