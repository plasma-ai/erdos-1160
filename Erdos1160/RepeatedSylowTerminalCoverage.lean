module

public import Erdos1160.RepeatedSylowBinaryBudget
public import Erdos1160.EventualSixFactorHighRoot
public import Erdos1160.Order7920Sylows

@[expose] public section

set_option maxHeartbeats 1500000

open Subgroup

namespace Erdos1160

/-- An actual prime-order Sylow subgroup whose cycle normalizer fits the component's binary allowance. -/
def HasRepeatedSylowBinaryBudget (z : ℕ) (S : FiniteGrp.{0}) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 0 < k ∧ ∃ P : Sylow p S, Nat.card P = p ∧
    Nat.card (Sylow p S) = k*p+1 ∧
    2 * (ordProj[2] (p-1) * ordProj[2] (k*p+1) * ordProj[2] k.factorial) ≤ 2^z * oddPart (Nat.card S)^2

theorem factor_binary_charge_le_of_repeated_sylow {S : FiniteGrp.{0}} [IsSimpleGroup S]
    (hS : ¬ IsMulCommutative S) {z : ℕ} (h : HasRepeatedSylowBinaryBudget z S) :
    2 * ordProj[2] (Nat.card S) * ordProj[2] (Nat.card (OuterAutomorphismGroup S)) ≤ 2^z * oddPart (Nat.card S)^2 := by
  obtain ⟨p,k,hp,ho,hk,P,hP,hc,hb⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  exact factor_binary_charge_le_of_aut hS ((Nat.mul_le_mul_left 2 (binary_mulAut_le_repeated_sylow P hP ho hk hc)).trans hb)

theorem repeated_sylow_binary_budget_7920 {S : FiniteGrp.{0}} [IsSimpleGroup S] (hS : Nat.card S = 7920) :
    HasRepeatedSylowBinaryBudget 0 S := by
  let P : Sylow 11 S := default
  obtain ⟨hP,hc,_,_⟩ := Order7920.eleven S hS P
  exact ⟨11,13,by decide,by decide,by decide,P,hP,hc,by rw [hS]; decide +kernel⟩

/-- This is the core cutoff used by the high-row remainder, with room for z excess bits per component. -/
theorem hasSmallTwoPartCoreQuotient_of_repeated_sylow_profile {G : FiniteGrp.{0}} {n U k z : ℕ}
    (F : Fin k → FiniteGrp.{0}) [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (hD : HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G)))
    (hF : ∀ i, HasRepeatedSylowBinaryBudget z (F i)) (hG : Nat.card G = n)
    (hU : 2*(oddPart n).log2+1+k*z ≤ U) : HasSmallTwoPartCoreQuotient U G := by
  apply hasSmallTwoPartCoreQuotient_of_terminal_binary_allowance hG hU
  exact binaryPart_le_of_factorwise_socle_allowance (z := z) F hN (FiniteGrp.of (G ⧸ solvableRadical G)) hD
    (fun i => factor_binary_charge_le_of_repeated_sylow (hN i) (hF i))

/-- Once the actual tuple census fits, the Sylow estimate puts this family directly inside the existing high-row class. -/
theorem eventualHighSixFactorClass_of_repeated_sylow_profile {G : FiniteGrp.{0}} {m n k : ℕ}
    (a : ℕ → ℕ) (hG : Nat.card G = n) (hnm : n < 2^m)
    (F : Fin k → FiniteGrp.{0}) [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (hD : HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G)))
    (hF : ∀ i, HasRepeatedSylowBinaryBudget 0 (F i))
    (hc : HasLowCostSocleProfileWith (fun r => gWith (fun D => IsSimpleGroup D ∧ ¬ IsMulCommutative D) r)
      (highSocleExcessBits (n.factorization 2) m) (FiniteGrp.of (G ⧸ solvableRadical G))) :
    eventualHighSixFactorClass a m n G := by
  refine Or.inr (Or.inr (Or.inl ⟨hasSmallTwoPartCoreQuotient_of_repeated_sylow_profile F hN hD hF hG ?_,hc⟩))
  simpa only [Nat.mul_zero,Nat.add_zero] using small_core_cutoff_le_highSocleCoreCutoff
    (odd_oddPart (hG ▸ Nat.card_pos.ne')).pos (by rw [two_pow_mul_oddPart]; exact hnm)

end Erdos1160
