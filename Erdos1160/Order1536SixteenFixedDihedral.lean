module

public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.Order256SixteenFixedInverters
public import Erdos1160.RestrictedKernelCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Combinatorics.Enumerative.Composition
import all Erdos1160.CentralSquareCompositionCount

/-!
# The sixteen-fixed dihedral quotient at order 1536

The kernel-rank allowance for a prescribed count of rotation-fixed elements
applies uniformly to every group of order 256. A composition count suffices
to sum it over all abelian kernels.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The number of rotation representatives allowed by the Frattini action. -/
def order256DihedralRotationCap (r : ℕ) : ℕ :=
  (3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2

/-- The rotation, inverter, and fixed-square allowance at a given kernel rank. -/
def order256SixteenFixedDihedralCap (r : ℕ) : ℕ :=
  order256DihedralRotationCap r * (order256SixteenFixedInverterCap r * 16)

/-- Count the sixteen-fixed part over a given kernel of order 256. -/
theorem gWith_sixteen_fixed_order256_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 256) :
    gWith (HasExactFixedDihedralRotation N 16) 1536 ≤
      order256SixteenFixedDihedralCap (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 8 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ order256DihedralRotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold order256DihedralRotationCap
    omega
  have h := gWith_exactFixed_dihedral_rotation_le N hN' (by decide : 16 < 2 ^ 8) P hP
    (fun a ha hF => card_order256_sixteen_fixed_inverters_le hN a ha hF)
  rwa [hN] at h

/-- The sixteen-fixed count is bounded by the weighted order-256 kernel
counts, with a separate weight at each generator rank. -/
theorem gWith_order1536_sixteen_fixed_dihedral_le_rank_sum
    (R : FiniteGrp.{0} → Prop) (B : Fin 9 → ℕ)
    (hB : ∀ r : Fin 9, gWith (fun N => R N ∧ Group.rank N = r.val) 256 ≤ B r) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ R N ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤
      ∑ r : Fin 9, B r * order256SixteenFixedDihedralCap r.val := by
  let Q (r : Fin 9) (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    (R N ∧ Group.rank N = r.val) ∧ HasExactFixedDihedralRotation N 16 E
  have hcover := Higman.gWith_le_sum_of_order_cover Q (n := 1536)
    (P := fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ R N ∧
      HasExactFixedDihedralRotation N 16 E) (by
      rintro E _ ⟨N, hN, hR, hF⟩
      have hRank := rank_le_of_card_two_pow N (show Nat.card N = 2 ^ 8 from hN)
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, ⟨hR, rfl⟩, hF⟩)
  refine hcover.trans (Finset.sum_le_sum fun r _ => ?_)
  have hfiber := gWith_by_restricted_kernel_le (fun N => R N ∧ Group.rank N = r.val)
    (fun N E => HasExactFixedDihedralRotation N 16 E) 256 1536
    (order256SixteenFixedDihedralCap r.val)
    (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h) (by
      rintro N hN ⟨_, hr⟩
      rw [← hr]
      exact gWith_sixteen_fixed_order256_kernel_le N hN)
  exact hfiber.trans (Nat.mul_le_mul_right _ (hB r))

/-- Positive compositions of eight cover the abelian groups of order 256. -/
theorem gWith_abelian_order256_le_composition : gWith IsAbelian 256 ≤ 128 := by
  classical
  let f (c : Composition 8) := cls (FiniteGrp.of (CompositionKernel c))
  have hcover : classesWith IsAbelian 256 ⊆ Set.range f := by
    rintro _ ⟨N, ⟨hN, hab⟩, rfl⟩
    obtain ⟨c, h⟩ := exists_compositionKernel 8 N hN hab
    exact ⟨c, (cls_eq_iff _ _).mpr ⟨h.some.symm⟩⟩
  change (classesWith IsAbelian 256).ncard ≤ 128
  refine (Set.ncard_le_ncard hcover (Set.finite_range f)).trans ?_
  rw [← Nat.card_coe_set_eq]
  refine (Finite.card_range_le f).trans_eq ?_
  rw [Nat.card_eq_fintype_card, composition_card]
  decide +kernel

/-- At most the stated number of order-1536 dihedral extensions have a
commutative kernel and a rotation fixing sixteen kernel elements. -/
theorem gWith_order1536_sixteen_fixed_abelian_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ IsAbelian N ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ 2 ^ 34 := by
  let C := 103219200
  have hCount := gWith_by_restricted_kernel_le IsAbelian
    (fun N E => HasExactFixedDihedralRotation N 16 E) 256 1536 C
    (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h) (by
      intro N hN _
      have hRank := rank_le_of_card_two_pow N (show Nat.card N = 2 ^ 8 from hN)
      have hC : ∀ i : Fin 9, order256SixteenFixedDihedralCap i.val ≤ C := by decide +kernel
      exact (gWith_sixteen_fixed_order256_kernel_le N hN).trans
        (hC ⟨Group.rank N, by omega⟩))
  exact hCount.trans ((Nat.mul_le_mul_right C gWith_abelian_order256_le_composition).trans
    (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_abelian_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_abelian_dihedral_le

/-- info: 'Erdos1160.gWith_sixteen_fixed_order256_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_sixteen_fixed_order256_kernel_le

/-- info: 'Erdos1160.gWith_order1536_sixteen_fixed_dihedral_le_rank_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_sixteen_fixed_dihedral_le_rank_sum

/-- info: 'Erdos1160.gWith_abelian_order256_le_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_order256_le_composition
