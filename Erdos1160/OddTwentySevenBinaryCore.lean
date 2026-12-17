module

public import Erdos1160.Order27648NormalCore
public import Erdos1160.OddPartTwentySevenNormalCount
import Erdos1160.Order864TightCount
import Erdos1160.OrderTwoHundredSixteenCompatible
import Erdos1160.OrderFourHundredThirtyTwoSharp
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderTwentySeven
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.RestrictedKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.PrimeSquareBinaryInterval
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.SylowCore

/-! # A uniform count for binary cores with normal Sylow three in the quotient -/

@[expose] public section

namespace Erdos1160.CubeInterval

open Finset

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def quotient : Fin 6 → ℕ := ![5, 30, 99, 2212, 669172, 96252704]

private theorem quotient_le (i : Fin 6) : g (2 ^ i.val * 27) ≤ quotient i := by
  fin_cases i
  · exact g_twenty_seven_le_five
  · exact g_fifty_four_le_thirty
  · exact g_one_hundred_eight_le_99
  · exact g_two_hundred_sixteen_le_2212
  · exact g_four_hundred_thirty_two_le_669172
  · exact order864_le_96252704

private def weight (r b : ℕ) : ℕ :=
  (3 ^ 8) ^ 3 * 2 ^ (min 3 b * r.choose 2) * (2 ^ (r - 4)) ^ (b + 1).choose 2

private def term (a : ℕ) (i : Fin 6) : ℕ :=
  SquareKernel.kernels (a - i.val) * (quotient i * weight (a - i.val) i.val)

private def coreAt (a : ℕ) (i : Fin 6) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - i.val) ∧ Order27648CoreExtension i.val N E

private theorem term_le {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) (i : Fin 6) :
    gWith (coreAt a i) (2 ^ a * 27) ≤ term a i := by
  let b := i.val
  let r := a - b
  have hr : 6 ≤ r := by dsimp [r, b]; omega
  have hr' : r ≤ 13 := by dsimp [r]; omega
  have hfixed (N Q : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ r)
      (hQ : Nat.card Q = 2 ^ b * 27) (hm : Order27648HallModel b Q) :
      gWith (fun E => ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E Q))
        (2 ^ a * 27) ≤ weight r b := by
    obtain ⟨j, ⟨e⟩⟩ := hm
    let C := primeCubeQuotientCover 3 b (by decide)
    have hS (S : Sylow 3 (MulAut N)) : Nat.card S ≤ 3 ^ 8 := by
      have hbound : ∀ d : Fin 14,
          3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 3 ^ 8 := by decide +kernel
      exact (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
        (IsPGroup.of_card hN) S)).trans
          (hbound ⟨Group.rank N, by have := rank_le_of_card_two_pow N hN; omega⟩)
    have h := order27648_fixed_semidirect_le N (C.action j) hN (C.card_kernel j)
      (C.card_complement j)
      (rank_primeCubeQuotientCover_complement_le_three_of_three_mod_four 3 b (by decide) j)
      (show 0 < 3 ^ 8 by decide) (by omega) hS
    rw [hN, Nat.card_congr e.symm.toEquiv, hQ, ← mul_assoc, ← pow_add,
      show r + b = a by dsimp [r, b]; omega] at h
    refine (Higman.gWith_le_of_order_cover (Q := fun E =>
      ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E _)) ?_).trans h
    rintro E _ ⟨ho, ⟨S⟩⟩
    exact ⟨ho, ⟨changeQuotient e S⟩⟩
  have hc (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ r) :
      gWith (Order27648CoreExtension b N) (2 ^ a * 27) ≤ quotient i * weight r b := by
    refine (gWith_by_restricted_kernel_le (Order27648HallModel b)
      (fun Q E => ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E Q))
      (2 ^ b * 27) (2 ^ a * 27) _ ?_ (fun Q hQ hm => hfixed N Q hN hQ hm)).trans ?_
    · rintro _ _ _ e ⟨ho, ⟨S⟩⟩
      exact ⟨ho, ⟨changeQuotient e.symm S⟩⟩
    · exact Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
        (classes_finite _)).trans (quotient_le i))
  exact (gWith_by_kernel_le (Order27648CoreExtension b) (2 ^ r) (2 ^ a * 27) _ (by
    rintro _ _ _ e ⟨Q, hQ, hm, ho, ⟨S⟩⟩
    exact ⟨Q, hQ, hm, ho, ⟨changeKernel e S⟩⟩) hc).trans
      (Nat.mul_le_mul_right _ (SquareKernel.kernels_le r hr'))

def NormalCore (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalTernarySubgroup G ∧ HasNormalSylowThreeInBinaryCoreQuotient G

theorem normal_le {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) :
    gWith NormalCore (2 ^ a * 27) ≤
      (if a = 11 then 2 ^ 190 else if a = 12 then 2 ^ 237 else 2 ^ 282) := by
  have hcov : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ a * 27 → NormalCore G →
      ∃ i : Fin 6, coreAt a i G := by
    rintro G hG ⟨ho, P, S, hS⟩
    obtain ⟨b, hb, hQ, _⟩ := exists_card_sylow_core_quotient P hG (by decide : ¬ 2 ∣ 27)
    let : S.toSubgroup.Normal := hS
    obtain ⟨hcard, hc⟩ := odd_part_twenty_seven_core_normal_sylow_selfCentralizing P hG hQ S hS
    let D := primeCubeQuotientCover 3 b (by decide)
    obtain ⟨i, he⟩ := D.covers hQ S.toSubgroup hcard hc
    have hb6 : b < 6 := by
      by_contra! h
      have h64 : (2 : ℕ) ^ 6 ≤ 2 ^ b := Nat.pow_le_pow_right Nat.two_pos h
      exact (by decide : ¬ (2 : ℕ) ^ 6 ≤ 2 * 3 ^ 3) (h64.trans (D.binary_le_of_nonempty ⟨i⟩))
    have hK : Nat.card P.normalCore = 2 ^ (a - b) := by
      have hprod := P.normalCore.card_mul_index
      rw [P.normalCore.index_eq_card, hQ, hG, ← mul_assoc] at hprod
      have hpow := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 27) hprod
      rw [← Nat.sub_add_cancel hb, pow_add] at hpow
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) hpow
    exact ⟨⟨b, hb6⟩, FiniteGrp.of P.normalCore, hK,
      FiniteGrp.of (G ⧸ P.normalCore), hQ, ⟨i, he⟩, ho,
      ⟨extensionOfQuotient _ (MulEquiv.refl _)⟩⟩
  refine (Higman.gWith_le_sum_of_order_cover (coreAt a) hcov).trans
    ((sum_le_sum fun i _ => term_le ha ha' i).trans ?_)
  interval_cases a <;> decide +kernel

end Erdos1160.CubeInterval

/-- info: 'Erdos1160.CubeInterval.normal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CubeInterval.normal_le
