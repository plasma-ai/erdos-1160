module

public import Erdos1160.AlternatingFourOddKernelCount
public import Erdos1160.FourTimesOddTransferCount
public import Erdos1160.SolvableFourOddKernel
import Erdos1160.HigmanThirdLayerRankOneUnion
import OddOrder.FeitThompson

/-! # Solvable groups of order twelve times an odd integer -/

@[expose] public section

namespace Erdos1160

/-- The two possible odd-kernel quotient types give an explicit count for
all solvable groups of order twelve times an odd number. -/
theorem gWith_solvable_twelve_mul_odd_le {k : ℕ} (hk : Odd k) :
    gWith (fun G => Group.IsSolvable G) (12 * k) ≤
      ((3 * k) ^ 2 + (3 * k) ^ 4) * g (3 * k) + g k * k ^ (k.primeFactorsList.length + 3) := by
  let q := 3 * k
  have hq : Odd q := (show Odd 3 by decide).mul hk
  let H := HasNormalSolvable q
  let A := ExtensionOfKernelOrder k (alternatingGroup (Fin 4))
  let P : Bool → FiniteGrp.{0} → Prop := fun b => if b then H else A
  have hsplit := Higman.gWith_le_sum_of_order_cover (n := 12 * k)
    (P := fun G => Group.IsSolvable G) P (by
      intro G hG hsol
      let : Group.IsSolvable G := hsol
      have hn : Nat.card G = 4 * q := hG.trans (by dsimp [q]; omega)
      obtain ⟨K, hnormal, hodd, hK⟩ := exists_normal_odd_kernel_quotient_four_or_alternating_four hq hn
      let : K.Normal := hnormal
      have hprod := K.card_eq_card_quotient_mul_card_subgroup
      rcases hK with h₄ | he
      · refine ⟨true, ?_⟩
        change HasNormalSolvable q G
        exact ⟨K, hnormal, OddOrder.feitThompson (G := K) hodd, by rw [h₄, hn] at hprod; omega⟩
      · refine ⟨false, ?_⟩
        obtain ⟨e⟩ := he
        have h₁₂ : Nat.card (G ⧸ K) = 12 := (Nat.card_congr e.toEquiv).trans
          (alternatingGroup.card_of_card_eq_four (by simp))
        rw [h₁₂, hG] at hprod
        have hcard : Nat.card K = k := by omega
        change ExtensionOfKernelOrder k (alternatingGroup (Fin 4)) G
        simpa only [hcard] using extensionOfKernelOrder_of_quotient K e)
  have hH := gWith_four_mul_normal_solvable_le_of_sylow_aut_bound (B := q ^ 2) hq (by
    intro K hK S
    have hodd : Odd (Nat.card K) := hK ▸ hq
    let : Group.IsSolvable K := OddOrder.feitThompson hodd
    simpa only [hK] using card_sylow_two_mulAut_odd_solvable_le hodd S)
  have hA := gWith_alternating_four_odd_kernel_order_le hk
  rw [show 4 * q = 12 * k by dsimp [q]; omega] at hH
  rw [mul_comm k 12] at hA
  rw [← pow_mul, show 2 * 2 = 4 by decide] at hH
  apply hsplit.trans
  simpa [P, H, A, q, Fintype.sum_bool, add_comm] using Nat.add_le_add hH hA

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_twelve_mul_odd_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_twelve_mul_odd_le
