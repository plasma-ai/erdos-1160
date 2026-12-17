module

public import Erdos1160.Definitions

import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.OddPartThreeSplitCount
import Erdos1160.OrderEightPrimeActions
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.PrimeDihedralExtensionCount
import Erdos1160.PrimeThreeModFourDihedral

import Mathlib.Tactic.IntervalCases

/-!
# An upper bound for the number of groups of order 3968
-/

@[expose] public section

namespace Erdos1160

local instance order3968PrimeThirtyOne : Fact (Nat.Prime 31) := ⟨by decide⟩

private theorem thirty_one_sq_not_dvd_card_mulAut_of_small_binary_order
    {P : Type} [Group P] [Finite P] {r : ℕ} (hr : r ≤ 7) (hP : Nat.card P = 2 ^ r) :
    ¬ 31 ^ 2 ∣ Nat.card (MulAut P) := by
  intro h
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut (IsPGroup.of_card hP)
    (by decide : Nat.Prime 31) (by decide) h
  have hrank := (rank_le_of_card_two_pow P hP).trans hr
  generalize hdim : Group.rank P = d at hdiv hrank
  interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

private theorem order3968_normal_two_le : gWith HasNormalSylowTwo 3968 ≤ 2 * g 128 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 31 7 2 (by decide)
  intro P hP
  let C := Multiplicative (ZMod 31)
  have hC : Nat.card C = 31 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives hC
    (thirty_one_sq_not_dvd_card_mulAut_of_small_binary_order le_rfl hP)
  exact ⟨Bool, inferInstance, (fun b => if b then ψ else 1), by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool], hψ⟩

private theorem order3968_dihedral_le :
    gWith (ExtensionOfKernelOrder 64 (DihedralGroup 31)) 3968 ≤ g 64 * (31 * 64 ^ 6 * 64) := by
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (DihedralGroup 31)))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let : Finite (MulAut N) :=
      Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let R : Sylow 31 (MulAut N) := default
    have hnd := thirty_one_sq_not_dvd_card_mulAut_of_small_binary_order (r := 6) (by decide) hN
    obtain ⟨j, hj⟩ := R.isPGroup'.exists_card_eq
    have hd := R.toSubgroup.card_subgroup_dvd_card
    rw [show Nat.card R.toSubgroup = 31 ^ j from hj] at hd
    have hj1 : j ≤ 1 := by
      by_contra! hlo
      exact hnd ((pow_dvd_pow 31 (by omega : 2 ≤ j)).trans hd)
    have hR : Nat.card R ≤ 31 := by
      rw [hj, ← pow_one (31 : ℕ)]
      exact Nat.pow_le_pow_right (by decide) hj1
    have h := gWith_dihedralPrime_fixed_kernel_le_of_sylow_card N (r := 6) (by decide : 31 ≠ 2) hN R hR
    simpa only [hN, show (64 : ℕ) * (2 * 31) = 3968 by decide, show (2 : ℕ) ^ 6 = 64 by decide] using h

/-- The normal Sylow-two case and the dihedral quotient case cover order 3968. -/
theorem g_order3968_le : g 3968 ≤ 145610523889777962 := by
  let A := classesWith HasNormalSylowTwo 3968
  let B := classesWith (ExtensionOfKernelOrder 64 (DihedralGroup 31)) 3968
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 3968} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hTwo : HasNormalSylowTwo G
    · exact Or.inl ⟨G, ⟨hG, hTwo⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
        (p := 31) (a := 7) G hG (by decide) hTwo⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 2 * g 128 + g 64 * (31 * 64 ^ 6 * 64) := Nat.add_le_add order3968_normal_two_le order3968_dihedral_le
    _ ≤ _ := by
      have h := Nat.add_le_add (Nat.mul_le_mul_left 2 g_one_hundred_twenty_eight_le_73365)
        (Nat.mul_le_mul_right (31 * 64 ^ 6 * 64) g_sixty_four_le_1068)
      exact h.trans_eq (by decide)

end Erdos1160
