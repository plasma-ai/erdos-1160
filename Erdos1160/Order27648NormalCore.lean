module

public import Erdos1160.Order27648NormalCounts
public import Erdos1160.Order27648FixedRelators
import all Erdos1160.Order9216CoreCount
public import Erdos1160.PrimeCubeQuotientCoverRank
import Erdos1160.RestrictedKernelCount
import Erdos1160.SemidirectExactSylowBound
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.OrderTwoHundredSixteenNormalOrbits
import Erdos1160.OrderTwoHundredSixteenCompatible
import Erdos1160.OrderFourHundredThirtyTwoSharp
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderFiftyFour
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount

@[expose] public section

open Finset

namespace Erdos1160

def Order27648HallModel (b : ℕ) (Q : FiniteGrp.{0}) : Prop :=
  ∃ i : (primeCubeQuotientCover 3 b (by decide)).Index,
    Nonempty (Q ≃* (primeCubeQuotientCover 3 b (by decide)).kernel i ⋊[
      (primeCubeQuotientCover 3 b (by decide)).action i]
      (primeCubeQuotientCover 3 b (by decide)).complement i)

def Order27648CoreExtension (b : ℕ) (N E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 27 ∧ Order27648HallModel b Q ∧ ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E Q)

/-- The Sylow two core has rank at least six and its quotient has normal Sylow three. -/
def Order27648NormalCore (G : FiniteGrp.{0}) : Prop :=
  ∃ b, (1 ≤ b ∧ b ≤ 4) ∧ ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - b) ∧
    6 ≤ Group.rank N ∧ Order27648CoreExtension b N G

private def coreAt (k : Fin 4 × Fin 4) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - (k.1.val + 1)) ∧ Group.rank N = 6 + k.2.val ∧
    Order27648CoreExtension (k.1.val + 1) N E

private def quotientCap : Fin 4 → ℕ := ![30, 99, 2212, 669172]

private theorem quotient_le (i : Fin 4) : g (2 ^ (i.val + 1) * 27) ≤ quotientCap i := by
  fin_cases i
  · exact g_fifty_four_le_thirty
  · exact g_one_hundred_eight_le_99
  · exact g_two_hundred_sixteen_le_2212
  · exact g_four_hundred_thirty_two_le_669172

private noncomputable def weight (k : Fin 4 × Fin 4) : ℕ :=
  let b := k.1.val + 1
  let n := 10 - b
  let r := 6 + k.2.val
  let B := 3 ^ (r / 2 + (r / 2).factorial.factorization 3)
  order9216KernelCap k.1 ⟨k.2.val + 2, by omega⟩ * (quotientCap k.1 *
    (B ^ 3 * 2 ^ (min 3 b * n.choose 2) * (2 ^ (n - 4)) ^ (b + 1).choose 2))

private theorem coreAt_le (k : Fin 4 × Fin 4) : gWith (coreAt k) 27648 ≤ weight k := by
  let b := k.1.val + 1
  let n := 10 - b
  let r := 6 + k.2.val
  let B := 3 ^ (r / 2 + (r / 2).factorial.factorization 3)
  let w := B ^ 3 * 2 ^ (min 3 b * n.choose 2) * (2 ^ (n - 4)) ^ (b + 1).choose 2
  by_cases hr : r ≤ n
  · have hfixed (N Q : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ n) (hrank : Group.rank N = r)
        (hQ : Nat.card Q = 2 ^ b * 27) (hm : Order27648HallModel b Q) :
        gWith (fun E => ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E Q)) 27648 ≤ w := by
      obtain ⟨j, ⟨e⟩⟩ := hm
      let C := primeCubeQuotientCover 3 b (by decide)
      have hS (S : Sylow 3 (MulAut N)) : Nat.card S ≤ B := by
        unfold B
        rw [← hrank]
        exact Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
          (IsPGroup.of_card hN) S)
      have h := order27648_fixed_semidirect_le N (C.action j) hN (C.card_kernel j) (C.card_complement j)
        (rank_primeCubeQuotientCover_complement_le_three_of_three_mod_four 3 b (by decide) j)
        (show 0 < B by dsimp [B]; positivity) (by dsimp [n,b]; omega) hS
      rw [hN, Nat.card_congr e.symm.toEquiv, hQ] at h
      have hn : 2 ^ n * (2 ^ b * 27) = 27648 := by
        have hsize : ∀ i : Fin 4, 2 ^ (10 - (i.val + 1)) * (2 ^ (i.val + 1) * 27) = 27648 := by decide +kernel
        exact hsize k.1
      rw [hn] at h
      refine (Higman.gWith_le_of_order_cover (Q := fun E => ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E _)) ?_).trans h
      rintro E _ ⟨ho,⟨S⟩⟩
      exact ⟨ho,⟨changeQuotient e S⟩⟩
    have hc (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ n) (hrank : Group.rank N = r) :
        gWith (Order27648CoreExtension b N) 27648 ≤ quotientCap k.1 * w := by
      refine (gWith_by_restricted_kernel_le (Order27648HallModel b) (fun Q E => ¬ HasNormalTernarySubgroup E ∧ Nonempty (GroupExtension N E Q))
        (2 ^ b * 27) 27648 w ?_ (fun Q hQ hm => hfixed N Q hN hrank hQ hm)).trans ?_
      · rintro _ _ _ e ⟨ho,⟨S⟩⟩
        exact ⟨ho,⟨changeQuotient e.symm S⟩⟩
      · exact Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
          (classes_finite _)).trans (quotient_le k.1))
    have hj : 4 + (k.2.val + 2) = r := by dsimp [r]; omega
    have hk := kernel_cap k.1 (⟨k.2.val + 2, by omega⟩ : Fin 6)
    simp only [hj] at hk
    exact (gWith_by_restricted_kernel_le (fun N => Group.rank N = r) (Order27648CoreExtension b)
      (2 ^ n) 27648 (quotientCap k.1 * w) (by
        rintro _ _ _ e ⟨Q, hQ, hm, ho, ⟨S⟩⟩
        exact ⟨Q, hQ, hm, ho, ⟨changeKernel e S⟩⟩) hc).trans (Nat.mul_le_mul_right _ (hk hr))
  · have he : classesWith (coreAt k) 27648 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨E, ⟨_, N, hN, hR, _⟩, rfl⟩
      exact hr (hR.symm.trans_le (rank_le_of_card_two_pow N hN))
    change (classesWith (coreAt k) 27648).ncard ≤ _
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

private theorem normal_core_sum : gWith Order27648NormalCore 27648 ≤ ∑ k, weight k := by
  refine (Higman.gWith_le_sum_of_order_cover coreAt (n := 27648) ?_).trans
    (sum_le_sum fun k _ => coreAt_le k)
  rintro E _ ⟨b, ⟨hb,hb'⟩, N, hN, hr, hQ⟩
  have hu := rank_le_of_card_two_pow N hN
  let i : Fin 4 := ⟨b - 1, by omega⟩
  let j : Fin 4 := ⟨Group.rank N - 6, by omega⟩
  have he : i.val + 1 = b := by dsimp [i]; omega
  refine ⟨(i,j), N, ?_, ?_, ?_⟩
  · simpa only [he] using hN
  · dsimp [j]; omega
  · simpa only [he] using hQ

theorem order27648_normal_core_le : gWith Order27648NormalCore 27648 ≤
    1030852673566881080426784851515932672 := by
  exact normal_core_sum.trans (by decide +kernel)

end Erdos1160
