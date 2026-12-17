module

public import Erdos1160.FrattiniSquareFiber
public import Erdos1160.FrattiniCentralGeneratorCount

@[expose] public section

open Subgroup

namespace Erdos1160

/-- For a noncentral Frattini subgroup, each central generator in the
Frattini quotient compensates for a factor of two in the center order. -/
theorem gWith_frattini_index_two_mul_card_le_noncentral (L : Type) [Group L] [Finite L]
    (hL : IsPGroup 2 L) (hn : ¬ frattini L ≤ center L) :
    gWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L) * Nat.card L ≤
      Nat.card (frattini L) ^ Group.rank L * Nat.card (frattini L ⊓ center L : Subgroup L) ^ 2 := by
  let C := frattini L ⊓ center L
  have hlt : C < frattini L := inf_lt_left.mpr hn
  have hsm : Nat.card C * 2 ≤ Nat.card (frattini L) := by
    obtain ⟨m, hm⟩ := card_dvd_of_le hlt.le
    have h := card_lt_of_lt hlt
    have hm2 : 2 ≤ m := by
      by_contra! hh
      interval_cases m <;> simp_all
    rw [hm]
    exact Nat.mul_le_mul_left _ hm2
  obtain ⟨k, j, hr, hZ, hK⟩ := card_frattini_kernel_le_central_generator_bound hL
  have hI := gWith_frattini_index_two_mul_center_index_le_fixed_square L hL
  let X := gWith (HasFrattiniIndexTwoKernel L) (2 * Nat.card L)
  calc
    X * Nat.card L = X * (center L).index * Nat.card (center L) := by
      rw [mul_assoc, (center L).index_mul_card]
    _ ≤ (Nat.card C ^ k * Nat.card (frattini L) ^ j) * Nat.card C * Nat.card (center L) :=
      Nat.mul_le_mul_right _ (hI.trans (Nat.mul_le_mul_right _ hK))
    _ = (Nat.card C * 2) ^ k * Nat.card (frattini L) ^ j * Nat.card C ^ 2 := by rw [hZ, mul_pow]; ring
    _ ≤ Nat.card (frattini L) ^ k * Nat.card (frattini L) ^ j * Nat.card C ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsm _))
    _ = _ := by rw [← pow_add, hr]

end Erdos1160
