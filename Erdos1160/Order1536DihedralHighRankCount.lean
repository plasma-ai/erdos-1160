module

public import Erdos1160.DihedralBoundedFixedRotationCount
public import Erdos1160.Order1536DihedralHighRankInverters
public import Erdos1160.OrderTwoFiftySixRankSevenCount
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount

/-!
# Order-1536 dihedral quotients with high-rank kernels

The order-256 kernels of ranks seven and eight give separate contributions.
The rotation may fix at most sixteen kernel elements.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory

private def highRankDihedralKernelCap (r : ℕ) : ℕ :=
  if r = 7 then 40 * (5880 * 128 * 16) else 121 * (705600 * 16)

private theorem gWith_order1536_dihedral_high_rank_fixed_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hr : 7 ≤ Group.rank N) :
    gWith (HasAtMostFixedDihedralRotation N 16) 1536 ≤ highRankDihedralKernelCap (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  let r := Group.rank N
  let C := if r = 7 then 40 else 121
  let B := if r = 7 then 5880 * 128 else 705600
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini hp P
  have hcard := Nat.le_of_dvd (by positivity) hdiv
  have hr' := rank_le_of_card_two_pow N (a := 8) hN
  have hP : (Nat.card P - 1) / 2 ≤ C := by
    have hcap : ∀ r : Fin 9, 7 ≤ r.val →
        3 ^ (r.val / 2 + (r.val / 2).factorial.factorization 3) ≤
          if r.val = 7 then 81 else 243 := by decide +kernel
    have hcard' := hcard.trans (hcap ⟨r, by omega⟩ hr)
    change Nat.card P ≤ if r = 7 then 81 else 243 at hcard'
    change (Nat.card P - 1) / 2 ≤ if r = 7 then 40 else 121
    by_cases h : r = 7 <;> simp only [h, ↓reduceIte] at hcard' ⊢ <;> omega
  have h := gWith_atMostFixed_dihedral_rotation_le N hN (by decide : 16 < 2 ^ 8) P hP
    (fun a ha hF => card_order_two_fifty_six_high_rank_inverters_le hN hr a ha hF)
  rw [hN] at h
  change gWith (HasAtMostFixedDihedralRotation N 16) 1536 ≤ C * (B * 16) at h
  change _ ≤ highRankDihedralKernelCap r
  by_cases hRank : r = 7 <;> simpa [C, B, highRankDihedralKernelCap, hRank] using h

/-- The dihedral branch with an order-256 kernel of rank at least seven and
at most sixteen rotation-fixed elements has at most 247991116800 classes. -/
theorem gWith_order1536_dihedral_high_rank_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 7 ≤ Group.rank N ∧
      HasAtMostFixedDihedralRotation N 16 E) 1536 ≤ 247991116800 := by
  let R (i : Bool) (N : FiniteGrp.{0}) := Group.rank N = if i then 8 else 7
  let Q (i : Bool) (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0},
    Nat.card N = 256 ∧ R i N ∧ HasAtMostFixedDihedralRotation N 16 E
  let w (i : Bool) := highRankDihedralKernelCap (if i then 8 else 7)
  have hQ (i : Bool) : gWith (Q i) 1536 ≤ gWith (R i) 256 * w i := by
    apply gWith_by_restricted_kernel_le (R i) (fun N => HasAtMostFixedDihedralRotation N 16)
      256 1536 (w i)
    · exact fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h
    · intro N hN hR
      have hr : 7 ≤ Group.rank N := by
        change Group.rank N = if i then 8 else 7 at hR
        cases i <;> simp_all
      exact (gWith_order1536_dihedral_high_rank_fixed_kernel_le N hN hr)
        |>.trans_eq (congrArg highRankDihedralKernelCap hR)
  have hR (i : Bool) : gWith (R i) 256 ≤ if i then 1 else 512 := by
    cases i
    · exact g_two_fifty_six_rank_seven_le_five_hundred_twelve
    · exact g_two_fifty_six_rank_eight_le_one
  calc
    _ ≤ ∑ i, gWith (Q i) 1536 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hR, h⟩
      have hR' := rank_le_of_card_two_pow N (a := 8) hN
      rcases (show Group.rank N = 7 ∨ Group.rank N = 8 by omega) with hRank | hRank
      · exact ⟨false, N, hN, hRank, h⟩
      · exact ⟨true, N, hN, hRank, h⟩
    _ ≤ ∑ i : Bool, (if i then 1 else 512) * w i := Finset.sum_le_sum fun i _ =>
      (hQ i).trans (Nat.mul_le_mul_right _ (hR i))
    _ ≤ 247991116800 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_dihedral_high_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_dihedral_high_rank_le
