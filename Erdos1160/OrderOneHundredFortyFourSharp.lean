module

public import Erdos1160.OrderOneHundredFortyFour
public import Erdos1160.OrderOneHundredFortyFourNormalThreeSharp
public import Erdos1160.OrderOneHundredFortyFourNormalTwoSharp
public import Erdos1160.OrderSixteenTernarySylowActions
import all Erdos1160.OrderThirtyTwoMarkedCoordinates
import all Erdos1160.Order144NormalNine
import all Erdos1160.OddExtensionFibers

/-!
# Counting the order-144 split families by order-sixteen model
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private abbrev binaryModel (i : Fin 14) : FiniteGrp.{0} := FiniteGrp.of (OrderThirtyTwoQuotient i)

private def oddKernel (i : Fin 2) : FiniteGrp.{0} := ![Nine, Plane] i

private def oddKernelBudget (k : Fin 2) (i : Fin 14) : ℕ :=
  if k = 0 then 16 else orderSixteenTernaryPlaneBudget i

private def HasNormalNine (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9

private theorem normal_nine_count : gWith HasNormalNine 144 ≤ 1708 := by
  let P (i : Fin 2 × Fin 14) := HasSplitPresentation (oddKernel i.1) (binaryModel i.2)
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 144) (h : HasNormalNine G) : ∃ i, P i G := by
    obtain ⟨N, hNor, hN⟩ := h
    let : N.Normal := hNor
    have hindex : N.index = 16 := by
      have hm := N.card_mul_index
      rw [hN, hG] at hm
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hindex]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hQcard : Nat.card Q = 16 := hQ.symm.index_eq_card.symm.trans hindex
    obtain ⟨i, ⟨v⟩⟩ := order_thirty_two_parent_of_quotient Q hQcard
    let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
    rcases order_prime_square_models Nat.prime_three (FiniteGrp.of N) hN with hc | hp
    · obtain ⟨u⟩ := hc
      refine ⟨(0, i), ?_⟩
      let u' : N ≃* Nine := u
      change ∃ φ : OrderThirtyTwoQuotient i →* MulAut Nine, Nonempty
        (G ≃* Nine ⋊[φ] OrderThirtyTwoQuotient i)
      exact ⟨_, ⟨e.trans (SemidirectProduct.congr' u' v)⟩⟩
    · obtain ⟨u⟩ := hp
      refine ⟨(1, i), ?_⟩
      let u' : N ≃* Plane := u
      change ∃ φ : OrderThirtyTwoQuotient i →* MulAut Plane, Nonempty
        (G ≃* Plane ⋊[φ] OrderThirtyTwoQuotient i)
      exact ⟨_, ⟨e.trans (SemidirectProduct.congr' u' v)⟩⟩
  have hbound (k : Fin 2) (i : Fin 14) : gWith (P (k, i)) 144 ≤ oddKernelBudget k i := by
    fin_cases k
    · exact cyclic_nine_sixteen_splits_le (binaryModel i) (Nat.card_fin 16)
    · exact split_plane_order_sixteen_le i
  calc
    _ ≤ ∑ i, gWith (P i) 144 := gWith_le_sum_of_cover HasNormalNine P 144 hcover
    _ ≤ ∑ i : Fin 2 × Fin 14, oddKernelBudget i.1 i.2 :=
      sum_le_sum fun i _ => hbound i.1 i.2
    _ = 1708 := by decide

/-- The revised Sylow counts give at most 3,112 groups of order 144. -/
theorem g_one_hundred_forty_four_le_3112 : g 144 ≤ 3112 := by
  let A (G : FiniteGrp.{0}) := HasNormalThree G ∧ ¬ HasNormalNine G
  let P (i : Fin 3) : FiniteGrp.{0} → Prop := ![HasNormalSylowTwo, A, HasNormalNine] i
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 144) : ∃ i, P i G := by
    by_cases hn : HasNormalNine G
    · exact ⟨2, hn⟩
    rcases order_one_hundred_forty_four_normal_sylow_or_three G hG with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h, hn⟩
    · exact (hn h).elim
  have h := gWith_le_sum_of_cover (fun _ => True) P 144 (fun G hG _ => hcover G hG)
  rw [Fin.sum_univ_three] at h
  have h₂ := normal_sylow_two_order144_le_396
  have h₃ : gWith A 144 ≤ 1008 := normal_three_without_normal_nine_order144_le
  have h₉ := normal_nine_count
  have hg : gWith (fun _ => True) 144 = g 144 := by simp [g, gWith]
  change gWith (fun _ => True) 144 ≤ gWith HasNormalSylowTwo 144 + gWith A 144 +
    gWith HasNormalNine 144 at h
  omega

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_forty_four_le_3112' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_forty_four_le_3112
