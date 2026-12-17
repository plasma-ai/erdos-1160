module

public import Erdos1160.StrictHighTerminalFactorRemainder
public import Erdos1160.FrobeniusSimpleOrderSieve
public import Erdos1160.FourPrimeFactorSimpleOrders
public import Erdos1160.RadicalFreeProductSocleProfile

import all Erdos1160.StrictHighTerminalFactorRemainder
import Erdos1160.Order3600Simple
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Simple divisors of the actual socle in the strict high remainder -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The remaining direct factor has a Frobenius witness at each prime divisor. -/
def HasNoncatalogueFrobeniusSocleFactor (D : FiniteGrp.{0}) : Prop :=
  ∃ (k : ℕ) (F : Fin (k + 1) → FiniteGrp.{0}), Nonempty (socle D ≃* (∀ i, F i)) ∧
    (∀ i, IsSimpleGroup (F i) ∧ ¬ IsMulCommutative (F i)) ∧
    ∃ i, ¬ IsAlternatingOrProjectiveTwoFactor (F i) ∧
      let d := Nat.card (F i)
      d ∣ Nat.card D ∧ 168 ≤ d ∧ 5 ≤ d.primeFactorsList.length ∧ 3 ≤ d.primeFactors.card ∧
        (8 ∣ d ∨ 12 ∣ d) ∧ FrobeniusSimpleOrderCondition d

private theorem noncatalogue_simple_order_restrictions (S : FiniteGrp.{0}) [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hc : ¬ IsAlternatingOrProjectiveTwoFactor S) :
    let d := Nat.card S
    168 ≤ d ∧ 5 ≤ d.primeFactorsList.length ∧ 3 ≤ d.primeFactors.card ∧
      (8 ∣ d ∨ 12 ∣ d) ∧ FrobeniusSimpleOrderCondition d := by
  let d := Nat.card S
  have hn : ¬ Group.IsSolvable S := fun hs => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  have hlen : 5 ≤ d.primeFactorsList.length := by
    by_contra! h
    exact hc ⟨hnc, Or.inl ⟨5, le_rfl, alternating_five_of_nonsolvable_of_factor_length_le_four S hn (show d.primeFactorsList.length ≤ 4 by omega)⟩⟩
  have hp : 3 ≤ d.primeFactors.card := by
    have h := mt (isSolvable_of_primeFactors_card_le_two S) hn
    change ¬ d.primeFactors.card ≤ 2 at h
    omega
  have hdiv := eight_or_twelve_dvd_card_of_nonsolvable S hn
  refine ⟨?_, hlen, hp, hdiv, frobeniusSimpleOrderCondition_of_nonsolvable_simple S hn⟩
  change 168 ≤ d
  by_contra! h
  have finite_cases : ∀ i : Fin 168, 5 ≤ i.val.primeFactorsList.length → 3 ≤ i.val.primeFactors.card →
      (8 ∣ i.val ∨ 12 ∣ i.val) → i.val = 120 := by decide +kernel
  have hd : d = 120 := finite_cases ⟨d, h⟩ hlen hp hdiv
  have hs := card_cases_of_simple_dvd_3600 S hn (show d ∣ 3600 by rw [hd]; decide)
  change Nat.card S = 120 at hd
  omega

/-- One of the simple factors in the actual direct decomposition escapes both catalogues. -/
theorem hasNoncatalogueFrobeniusSocleFactor_of_radical_free (D : FiniteGrp.{0})
    (hrad : ∀ H : Subgroup D, H.Normal → Group.IsSolvable H → H = ⊥)
    (hne : Nat.card D ≠ 1) (hc : ¬ HasAlternatingOrProjectiveProductSocle D) :
    HasNoncatalogueFrobeniusSocleFactor D := by
  classical
  obtain ⟨k, s, hz, _, _, hd, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile D hrad
  cases k with
  | zero => exact (hne (hz.mp rfl)).elim
  | succ k =>
    have hi : ∃ i, ¬ IsAlternatingOrProjectiveTwoFactor (F i) := by
      by_contra! h
      exact hc ⟨D, ⟨MulEquiv.refl _⟩, k, s, F, fun i => ⟨(hF i).1, h i⟩, hrad, ⟨e⟩⟩
    obtain ⟨i, hi⟩ := hi
    let : IsSimpleGroup (F i) := (hF i).2.1
    refine ⟨k, F, ⟨e⟩, fun j => (hF j).2, i, hi, ?_, noncatalogue_simple_order_restrictions (F i) (hF i).2.2 hi⟩
    rw [(hF i).1]
    exact (dvd_prod_of_mem s (mem_univ i)).trans hd

theorem hasNoncatalogueFrobeniusSocleFactor_of_strictHighTerminalFactorClass
    {rank : ℕ → ℕ} {m n : ℕ} {G : FiniteGrp.{0}} (h : strictHighTerminalFactorClass rank m n G) :
    HasNoncatalogueFrobeniusSocleFactor (FiniteGrp.of (G ⧸ solvableRadical G)) := by
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  apply hasNoncatalogueFrobeniusSocleFactor_of_radical_free D (quotient_solvableRadical_no_solvable_normal_subgroup G)
  · intro he
    apply h.2.2.1
    change (Nat.card D).factorial ^ (Nat.card D).primeFactorsList.length ≤
      2 ^ highSocleExcessBits (n.factorization 2) m * chiefFactorEnvelope (Nat.card D)
    rw [he, Nat.factorial_one, one_pow]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.two_pow_pos _) (chiefFactorEnvelope_pos one_pos))
  · exact fun hc => h.1 (Or.inl hc)

/-- At each remaining order the count is supported on the explicitly restricted direct factors. -/
theorem strictHighBinaryHeavyTerminalFactorsAt_iff_frobenius {rank : ℕ → ℕ} {m : ℕ} :
    StrictHighBinaryHeavyTerminalFactorsAt rank m ↔
      1024 * (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
        gWith (fun G => (strictBeforeFieldProjectiveClass m n G ∧ strictHighTerminalFactorClass rank m n G) ∧
          HasNoncatalogueFrobeniusSocleFactor (FiniteGrp.of (G ⧸ solvableRadical G))) n) ≤ 23 * g (2 ^ m) := by
  unfold StrictHighBinaryHeavyTerminalFactorsAt
  suffices h : (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
      gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ strictHighTerminalFactorClass rank m n G) n) =
      ∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
        gWith (fun G => (strictBeforeFieldProjectiveClass m n G ∧ strictHighTerminalFactorClass rank m n G) ∧
          HasNoncatalogueFrobeniusSocleFactor (FiniteGrp.of (G ⧸ solvableRadical G))) n by rw [h]
  apply sum_congr rfl
  intro n _
  apply le_antisymm
  · exact Higman.gWith_le_of_order_cover fun _ _ h =>
      ⟨h, hasNoncatalogueFrobeniusSocleFactor_of_strictHighTerminalFactorClass h.2⟩
  · exact Higman.gWith_le_of_order_cover fun _ _ h => h.1

end Erdos1160

/-- info: 'Erdos1160.strictHighBinaryHeavyTerminalFactorsAt_iff_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictHighBinaryHeavyTerminalFactorsAt_iff_frobenius
