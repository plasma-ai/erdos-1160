module

public import Erdos1160.OrderTwoHundredFiftySixRankTwo
public import Erdos1160.RankTwoDihedralInverters
public import Erdos1160.RankTwoFrattiniRotation
public import Erdos1160.RestrictedKernelCount

/-!
# The rank-two kernel contribution at order 1536

For each kernel class, a reflection action is counted by its value on
one lift of a nonidentity coset of the Frattini subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The rank-two order-256 kernels give at most 2,260,729,856 classes per
fixed element of the rotation. -/
theorem order1536_dihedral_rank_two_exact_fixed_le (F : ℕ) (hF : F < 256) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 2 ∧
      HasExactFixedDihedralRotation N F E) 1536 ≤ 2260729856 * F := by
  have h := gWith_by_restricted_kernel_le (fun N => Group.rank N = 2)
    (fun N E => HasExactFixedDihedralRotation N F E) 256 1536 (256 * F)
    (fun N N' E e hP => hasExactFixedDihedralRotation_changeKernel N N' E (F := F) e hP)
    (fun N hN hr => by
      apply gWith_exactFixed_dihedral_rank_two_le_of_rotating_pair N hN hr F hF
      intro a ha
      have hp : IsPGroup 2 N := IsPGroup.of_card (n := 8) hN
      obtain ⟨u⟩ : Nonempty {x : N ⧸ frattini N // x ≠ 1} := Finite.card_pos_iff.mp (by
        rw [card_frattini_rank_two_nonidentity hp hr]
        decide)
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini N) u.val
      exact ⟨x, closure_pair_ternary_frattini_rank_two hp hr a ha
        (fun h => u.property (hx.symm.trans h))⟩)
  calc
    _ ≤ gWith (fun N => Group.rank N = 2) 256 * (256 * F) := h
    _ ≤ 8830976 * (256 * F) := Nat.mul_le_mul_right _ order256_rank_two_classes_le
    _ = _ := by rw [← Nat.mul_assoc, show (8830976 : ℕ) * 256 = 2260729856 by decide +kernel]

end Erdos1160

/-- info: 'Erdos1160.order1536_dihedral_rank_two_exact_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_dihedral_rank_two_exact_fixed_le
