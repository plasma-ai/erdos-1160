module

public import Erdos1160.OrderThirtyTwoRotationKernels
public import Erdos1160.OrderOneHundredNinetyTwoSharp
import all Erdos1160.OrderOneHundredNinetyTwoDihedral

/-!
# Filtering the mixed dihedral family at order 192
-/

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

private def kernelFrom (I : Finset (Fin 195)) (N : FiniteGrp.{0}) : Prop :=
  ∃ j ∈ I, Nonempty (N ≃* orderThirtyTwoRotationKernel j)

private theorem kernelFrom_card_le (I : Finset (Fin 195)) : gWith (kernelFrom I) 32 ≤ I.card := by
  let code (j : I) := cls (orderThirtyTwoRotationKernel j)
  have hsub : classesWith (kernelFrom I) 32 ⊆ Set.range code := by
    rintro _ ⟨N, ⟨_, j, hj, e⟩, rfl⟩
    exact ⟨⟨j, hj⟩, ((cls_eq_iff _ _).mpr e).symm⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hsub (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = I.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The kernel obstruction leaves at most six smaller rank kernels and
three further kernels, giving at most 1,008 classes in the dihedral family. -/
theorem gWith_order_one_hundred_ninety_two_dihedral_le_1008 :
    gWith OrderOneHundredNinetyTwoFixedRotation 192 ≤ 1008 := by
  let I := orderThirtyTwoLowRotationKernelIndices
  let J := orderThirtyTwoHighRotationKernelIndices
  let H (N E : FiniteGrp.{0}) := HasTwoFixedDihedralRotation N E
  let branch (R : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧ R N ∧ H N E
  have hlow : gWith (branch (kernelFrom I)) 192 ≤ 6 * 48 := by
    refine (gWith_by_restricted_kernel_le (kernelFrom I) H 32 192 48
      hasTwoFixedDihedralRotation_change_kernel (fun N hN ⟨j, hj, ⟨e⟩⟩ => ?_)).trans ?_
    · have hr := (Group.rank_congr e).trans_le (order_thirty_two_low_rotation_kernel_rank_le_three j hj)
      exact (gWith_two_fixed_order_thirty_two_kernel_le N hN).2 hr
    · exact Nat.mul_le_mul_right _ ((kernelFrom_card_le I).trans (by decide))
  have hhigh : gWith (branch (kernelFrom J)) 192 ≤ 3 * 240 := by
    refine (gWith_by_restricted_kernel_le (kernelFrom J) H 32 192 240
      hasTwoFixedDihedralRotation_change_kernel
      (fun N hN _ => (gWith_two_fixed_order_thirty_two_kernel_le N hN).1)).trans ?_
    exact Nat.mul_le_mul_right _ ((kernelFrom_card_le J).trans (by decide))
  let X := classesWith (branch (kernelFrom I)) 192
  let Y := classesWith (branch (kernelFrom J)) 192
  have hsub : classesWith OrderOneHundredNinetyTwoFixedRotation 192 ⊆ X ∪ Y := by
    rintro _ ⟨E, ⟨hE, N, hN, S, d, hd⟩, rfl⟩
    let α := S.conjAct d.rotation
    have hc : α ^ 3 = 1 := by
      change S.conjAct d.rotation ^ 3 = 1
      rw [← map_pow, d.rotation_cube, map_one]
    have hne : α ≠ 1 := by
      intro he
      change Nat.card {x : N // α x = x} = 2 at hd
      simp [he, hN] at hd
    have hα : orderOf α = 3 := orderOf_eq_prime hc hne
    obtain ⟨j, hj, he⟩ := order_thirty_two_two_fixed_rotation_kernel_cover N hN α hα hd
    rcases mem_union.mp hj with hl | hh
    · exact Or.inl ⟨E, ⟨hE, N, hN, ⟨j, hl, he⟩, S, d, hd⟩, rfl⟩
    · exact Or.inr ⟨E, ⟨hE, N, hN, ⟨j, hh, he⟩, S, d, hd⟩, rfl⟩
  calc
    _ ≤ (X ∪ Y).ncard := Set.ncard_le_ncard hsub
      ((classesWith_finite (branch (kernelFrom I)) 192).union (classesWith_finite (branch (kernelFrom J)) 192))
    _ ≤ X.ncard + Y.ncard := Set.ncard_union_le _ _
    _ ≤ 1008 := Nat.add_le_add hlow hhigh

/-- The retained kernels give at most 6,392 classes at order 192. -/
theorem g_one_hundred_ninety_two_le_6392 : g 192 ≤ 6392 :=
  g_one_hundred_ninety_two_le_of_sharp_fixed_rotation gWith_order_one_hundred_ninety_two_dihedral_le_1008

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le_6392' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_two_le_6392
