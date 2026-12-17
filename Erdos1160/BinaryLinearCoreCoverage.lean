module

public import Erdos1160.BinaryLinearCoreTail
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OddHolomorphCensus
import Erdos1160.OddParts
import Mathlib.Tactic.Linarith

/-! # Intrinsic coverage by the ranks of a self-centralizing binary core and its quotient -/

public section

namespace Erdos1160

private theorem rank_binary_core_le {G : FiniteGrp.{0}} (P : Sylow 2 G) :
    Group.rank P.normalCore ≤ (Nat.card G).factorization 2 := by
  let k := P.normalCore
  have hp : IsPGroup 2 k := P.isPGroup'.to_le P.normalCore_le
  obtain ⟨j, hj⟩ := hp.exists_card_eq
  apply (rank_le_prime_factor_length k).trans
  rw [hj, Nat.prime_two.primeFactorsList_pow, List.length_replicate]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (hj ▸ k.card_subgroup_dvd_card)

/-- The two ranks of the actual group suffice, even when the binary extension does not split. -/
theorem binaryLinearCoreClass_of_self_centralizing {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hn : Nat.card G = n) (hc : Subgroup.centralizer (P.normalCore : Set G) ≤ P.normalCore)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hcost : max 1 ((Group.rank P.normalCore) ^ 2) * Group.rank (G ⧸ P.normalCore) ≤
      binaryCoreMatrixBudget (n.factorization 2) (m - (n.factorization 2 + 1))) :
    BinaryLinearCoreClass m n G := by
  refine ⟨ht, P, Group.rank P.normalCore, hn ▸ rank_binary_core_le P, hcost, ?_⟩
  exact exists_faithful_binary_core_frattini_action P hc

/-- A self-centralizing binary core with a quotient of rank at most one sixty-fourth of the gap is covered. -/
theorem binaryLinearCoreClass_of_quotient_rank {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hn : Nat.card G = n) (hc : Subgroup.centralizer (P.normalCore : Set G) ≤ P.normalCore)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (hr : 64 * Group.rank (G ⧸ P.normalCore) ≤ m - (n.factorization 2 + 1)) :
    BinaryLinearCoreClass m n G := by
  let a := n.factorization 2
  let t := m - (a + 1)
  let w := max a t
  apply binaryLinearCoreClass_of_self_centralizing P hn hc ht
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
  have hd : Group.rank P.normalCore ≤ w := ((by simpa only [a, hn] using rank_binary_core_le P : Group.rank P.normalCore ≤ a)).trans (le_max_left ..)
  have hw : 1 ≤ w := (show 1 ≤ t by dsimp [t, a]; omega).trans (le_max_right ..)
  have hdim : max 1 (Group.rank P.normalCore ^ 2) ≤ w ^ 2 :=
    max_le (Nat.one_le_pow _ _ hw) (Nat.pow_le_pow_left hd _)
  calc
    _ = max 1 (Group.rank P.normalCore ^ 2) * (64 * Group.rank (G ⧸ P.normalCore)) := by ring
    _ ≤ w ^ 2 * t := Nat.mul_le_mul hdim hr

/-- On binary-light rows the cardinality and the self-centralizing condition alone suffice. -/
theorem binaryLinearCoreClass_of_binary_light {G : FiniteGrp.{0}} (P : Sylow 2 G) {m n : ℕ}
    (hn : Nat.card G = n) (hnm : n < 2 ^ m)
    (hc : Subgroup.centralizer (P.normalCore : Set G) ≤ P.normalCore)
    (ht : 256 ≤ m - (n.factorization 2 + 1))
    (ha : 9 * (n.factorization 2 + 1) ≤ m - (n.factorization 2 + 1)) :
    BinaryLinearCoreClass m n G := by
  let a := n.factorization 2
  let t := m - (a + 1)
  have hal : 9 * (a + 1) ≤ t := ha
  have hm : a + 1 + t = m := by dsimp [a, t] at *; omega
  have hd : Group.rank P.normalCore ≤ a + 1 := (by simpa only [a, hn] using rank_binary_core_le P : Group.rank P.normalCore ≤ a).trans (Nat.le_succ _)
  have hdim : max 1 (Group.rank P.normalCore ^ 2) ≤ (a+1)^2 :=
    max_le (Nat.one_le_pow _ _ (by omega)) (Nat.pow_le_pow_left hd _)
  have hQ : Nat.card (G ⧸ P.normalCore) < 2 ^ m :=
    ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective P.normalCore)).trans_eq hn).trans_lt hnm
  have hr : Group.rank (G ⧸ P.normalCore) ≤ m := by
    apply ((rank_le_prime_factor_length _).trans (factors_le_log_bits Nat.card_pos)).trans
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((Nat.log2_self_le Nat.card_pos.ne').trans_lt hQ)).le
  apply binaryLinearCoreClass_of_self_centralizing P hn hc ht
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
  change _ ≤ (max a t) ^ 2 * t
  rw [max_eq_right (show a ≤ t by omega)]
  have h₁ := Nat.pow_le_pow_left hal 2
  have h₂ : 9 * m ≤ 10 * t := by omega
  have h₃ := Nat.mul_le_mul h₁ h₂
  apply (Nat.mul_le_mul_right 64 (Nat.mul_le_mul hdim hr)).trans
  nlinarith only [h₃, show 0 ≤ t ^ 3 by positivity]

end Erdos1160

/-- info: 'Erdos1160.binaryLinearCoreClass_of_binary_light' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binaryLinearCoreClass_of_binary_light
