module

public import Erdos1160.OrderOneHundredFortyFourNormalTwo
import all Erdos1160.OrderOneHundredFortyFourNormalTwo
import all Erdos1160.OrderThirtyTwoMarkedCoordinates
import all Erdos1160.OrderFortyEightNormalTwo
import all Erdos1160.OddExtensionFibers

/-!
# Normal Sylow two groups of order 144 by kernel model
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private abbrev binaryModel (i : Fin 14) : FiniteGrp.{0} := FiniteGrp.of (OrderThirtyTwoQuotient i)

private theorem nonElementary_model (i : Fin 14) (hi : i ≠ 7) :
    cls (binaryModel i) ≠ cls BinaryFour := by
  have hsq (j : Fin 14) (hj : j ≠ 7) : ∃ a : Fin 16, orderSixteenCocycleParentMul j a a ≠ 0 := by
    fin_cases j <;> first | exact (hj rfl).elim | decide +kernel
  obtain ⟨a, ha⟩ := hsq i hi
  intro h
  obtain ⟨e⟩ := (cls_eq_iff (binaryModel i) BinaryFour).mp h
  let u : OrderThirtyTwoQuotient i ≃* Multiplicative (Fin 4 → ZMod 2) := e
  let x : OrderThirtyTwoQuotient i := a
  have hx : x * x = (1 : OrderThirtyTwoQuotient i) := by
    apply u.injective
    rw [map_mul, map_one]
    change Multiplicative.ofAdd ((u x).toAdd + (u x).toAdd) = (1 : Multiplicative (Fin 4 → ZMod 2))
    apply Multiplicative.toAdd.injective
    funext j
    exact (by decide : ∀ y : ZMod 2, y + y = 0) ((u x).toAdd j)
  exact ha hx

private def binaryKernelBudget (i : Fin 14) : ℕ :=
  if i = 7 then 162 else 18

/-- Separating the elementary abelian kernel bounds the normal Sylow two family by 396. -/
theorem normal_sylow_two_order144_le_396 : gWith HasNormalSylowTwo 144 ≤ 396 := by
  classical
  let R (i : Fin 14) (G : FiniteGrp.{0}) :=
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ HasSplitPresentation (binaryModel i) Q G
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 144) (h : HasNormalSylowTwo G) : ∃ i, R i G := by
    obtain ⟨N, hN, Q, hQ, φ, ⟨e⟩⟩ := exists_split_of_card_order_one_hundred_forty_four G hG h
    obtain ⟨i, ⟨u⟩⟩ := order_thirty_two_parent_of_quotient N hN
    let u' : N ≃* binaryModel i := u
    exact ⟨i, Q, hQ, _, ⟨e.trans (SemidirectProduct.congr' u' (MulEquiv.refl Q))⟩⟩
  have hbound (i : Fin 14) : gWith (R i) 144 ≤ binaryKernelBudget i := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let K := binaryModel i
    let S : Sylow 3 (MulAut K) := default
    let b := if i = 7 then 9 else 3
    have hK : Nat.card K = 2 ^ 4 := Nat.card_fin 16
    have hS : Nat.card S ≤ b := by
      have hm := order_sixteen_sylow_three_part_le hK S
      by_cases hi : i = 7
      · simp only [b, ite_eq_left hi]
        split at hm <;> omega
      · have hn : cls K ≠ cls BinaryFour := nonElementary_model i hi
        simpa only [b, ite_eq_right hi, ite_eq_right hn, add_zero] using hm
    have hb : 0 < b := by dsimp [b]; split <;> decide
    have hr := gWith_by_kernel_le (HasSplitPresentation K) 9 144 (b ^ 2)
      (by
        intro Q Q' G e h
        obtain ⟨φ, ⟨u⟩⟩ := h
        exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl K) e.symm)⟩⟩)
      (by
        intro Q hQ
        exact gWith_split_le_of_sylow_aut K Q 144 b 2 (IsPGroup.of_card (n := 2) hQ)
          (rank_le_two_of_card_prime_sq Nat.prime_three hQ) S hS hb)
    rw [g_nine] at hr
    exact hr.trans (by dsimp [binaryKernelBudget, b]; split <;> decide)
  calc
    _ ≤ ∑ i, gWith (R i) 144 := gWith_le_sum_of_cover HasNormalSylowTwo R 144 hcover
    _ ≤ ∑ i, binaryKernelBudget i := sum_le_sum fun i _ => hbound i
    _ = 396 := by decide

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order144_le_396' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order144_le_396
