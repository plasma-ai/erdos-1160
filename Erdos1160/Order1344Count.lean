module

public import Erdos1160.Order1344KernelCases
public import Erdos1160.Order1344KernelDescent
public import Erdos1160.Order1344KernelsTwoFour
public import Erdos1160.Order1344KernelEightCount
public import Erdos1160.Order1344Noncentral
public import Erdos1160.Order1344TransferCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredThirtySix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Groups of order 1344

The three Sylow seven counts reduce the group count to split extensions,
small kernels over the eight-point image, and two faithful permutation models.
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance order1344CountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private def order1344Families : Fin 8 → FiniteGrp.{0} → Prop :=
  ![HasNormalPrime 7, HasNormalPrime 3, HasOrder1344Split 192 7, HasOrder1344Split 448 3,
    HasOrder1344EightSylowQuotient 336 4, HasOrder1344EightSylowQuotient 168 8,
    HasOrder1344EightPointModel, HasOrder1344RegularInvolutionModel]

private theorem order1344_descended_family {Q G : FiniteGrp.{0}} {k : ℕ}
    (hG : Nat.card G = 1344) (hQ : Nat.card Q * k = 1344) (hc : Nat.card (Sylow 7 Q) = 8)
    (hk : k = 12 ∨ k = 24) (hExt : ExtensionOfKernelOrder k Q G) :
    ∃ i, order1344Families i G := by
  rcases order1344_kernel_twelve_or_twenty_four_descends hG hQ hc hk hExt with h | h | h
  · exact ⟨1, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩

private theorem order1344_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 1344) :
    ∃ i, order1344Families i G := by
  let P : Sylow 7 G := default
  rcases order1344_sylow_seven_counts hG with h | h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact ⟨0, P, P.normal_of_subsingleton, (order1344_sylow_seven_order_index hG P).1⟩
  · rcases order1344_eight_sylow_kernel_cases hG h with h | h | h | h
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · obtain ⟨Q, hQ, hc, hx⟩ := h
      exact order1344_descended_family hG (by rw [hQ]) hc (Or.inl rfl) hx
    · obtain ⟨Q, hQ, hc, hx⟩ := h
      exact order1344_descended_family hG (by rw [hQ]) hc (Or.inr rfl) hx
  · by_cases hc : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)
    · exact ⟨2, order1344_split_of_centralizing_seven hG P hc⟩
    · rcases order1344_noncentral_cases hG P h hc with h | h | h | h
      · exact ⟨5, h⟩
      · exact ⟨3, h⟩
      · exact ⟨6, h⟩
      · exact ⟨7, h⟩

private theorem gWith_order1344_eight_sylow_quotient_four_le :
    gWith (HasOrder1344EightSylowQuotient 336 4) 1344 ≤ 3543247355904 := by
  have h : gWith (fun Q => Nat.card (Sylow 7 Q) = 8) 336 ≤ g 336 := by
    simpa only [gWith, g, and_true] using
      (Higman.gWith_le_of_order_cover (Q := fun _ => True) (n := 336)
        (P := fun Q => Nat.card (Sylow 7 Q) = 8) fun _ _ _ => trivial)
  exact (gWith_extensionOfKernelOrder_by_restricted_quotient_le
    (fun Q => Nat.card (Sylow 7 Q) = 8) 4 336 _ gWith_order1344_kernel_four_le).trans
      (Nat.mul_le_mul_right _ (h.trans g_three_hundred_thirty_six_le_93864))

private theorem gWith_order1344_eight_sylow_quotient_eight_le :
    gWith (HasOrder1344EightSylowQuotient 168 8) 1344 ≤ 15414067200000 := by
  have h : gWith (fun Q => Nat.card (Sylow 7 Q) = 8) 168 ≤ g 168 := by
    simpa only [gWith, g, and_true] using
      (Higman.gWith_le_of_order_cover (Q := fun _ => True) (n := 168)
        (P := fun Q => Nat.card (Sylow 7 Q) = 8) fun _ _ _ => trivial)
  exact (gWith_extensionOfKernelOrder_by_restricted_quotient_le
    (fun Q => Nat.card (Sylow 7 Q) = 8) 8 168 _ gWith_order1344_kernel_eight_le).trans
      (Nat.mul_le_mul_right _ (h.trans g_one_hundred_sixty_eight_le_1400))

/-- The sharp quotient counts give an upper bound of 19,321,873,413,612 classes. -/
theorem g_order1344_le_19321873413612 : g 1344 ≤ 19321873413612 := by
  let B : Fin 8 → ℕ := ![4020480, 1990410240, 1026060, 1079619840,
    3543247355904, 15414067200000, 1625702400, 359858078688]
  have hB (i : Fin 8) : gWith (order1344Families i) 1344 ≤ B i := by
    fin_cases i
    · exact gWith_order1344_normal_seven_le
    · exact gWith_order1344_normal_three_le
    · exact gWith_order1344_split_seven_le
    · exact gWith_order1344_split_three_le
    · exact gWith_order1344_eight_sylow_quotient_four_le
    · exact gWith_order1344_eight_sylow_quotient_eight_le
    · exact gWith_order1344_eight_point_model_le
    · exact gWith_order1344_regular_involution_model_le
  calc
    g 1344 ≤ ∑ i, gWith (order1344Families i) 1344 := by
      simpa only [gWith, g, and_true] using
        (Higman.gWith_le_sum_of_order_cover (P := fun _ => True) order1344Families
          (n := 1344) fun G hG _ => order1344_cover G hG)
    _ ≤ ∑ i, B i := sum_le_sum fun i _ => hB i
    _ = 19321873413612 := by decide +kernel

/-- There are at most 78089608934892 isomorphism classes of groups of order 1344. -/
theorem g_order1344_le : g 1344 ≤ 78089608934892 :=
  g_order1344_le_19321873413612.trans (by decide)

/-- The bound fits a 47-bit allowance. -/
theorem g_order1344_le_two_pow47 : g 1344 ≤ 2 ^ 47 :=
  g_order1344_le.trans (by decide)

/-- info: 'Erdos1160.g_order1344_le_19321873413612' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_order1344_le_19321873413612

/-- info: 'Erdos1160.g_order1344_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_order1344_le

end Erdos1160
