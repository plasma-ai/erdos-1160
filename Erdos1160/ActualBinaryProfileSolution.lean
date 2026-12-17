module

public import Erdos1160.VariableOddCoreSolution
public import Erdos1160.ActualBinaryProfileTail
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.RelativeBinaryCoreCount
import Erdos1160.OddParts
import Mathlib.Tactic.Ring

/-! # The conditional remainder outside the actual binary quotient profiles -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- On a tall residual row every canonical quotient violates its individual paid cost. -/
theorem actual_binary_cost_of_outside_profiles {m n : ℕ} (G : FiniteGrp.{0}) (hG : Nat.card G = n)
    (ht : 165 ≤ m - (n.factorization 2 + 1)) (hta : m - (n.factorization 2 + 1) ≤ n.factorization 2)
    (h : ¬ AffordableActualBinaryProfile m n G) (P : Sylow 2 G) :
    let a := n.factorization 2
    let q := oddPart n
    let u := (Nat.card (G ⧸ P.normalCore)).factorization 2
    a ^ 2 * (m - (a + 1)) < 64 * (q * (u + (q.log2 + 1) * q.primeFactorsList.length)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let q := oddPart n
  let a := n.factorization 2
  have hq := odd_oddPart (hG ▸ Nat.card_pos.ne' : n ≠ 0)
  obtain ⟨u, hua, hD, hd⟩ := exists_card_sylow_core_quotient P (hG.trans (two_pow_mul_oddPart n).symm) hq.not_two_dvd_nat
  have huq := two_pow_exponent_le_of_dvd_factorial ((dvd_mul_right (2 ^ u) q).trans hd)
  have hf : (Nat.card (G ⧸ P.normalCore)).factorization 2 = u := by
    rw [hD, Nat.factorization_mul (Nat.two_pow_pos u).ne' hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  dsimp only
  rw [hf]
  apply lt_of_not_ge
  intro hcut
  exact h ⟨ht, hta, P, hf.symm ▸ mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_min hua huq)), hcut⟩⟩

open Classical in
/-- After the order exclusions, the actual binary quotient must exceed its individual census allowance. -/
def MovingNonsolvableOutsideActualProfilesAt (T : ℕ → ℕ → Prop) (b : ℕ → ℕ) (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter (fun n => b m < oddPart n ∧ ¬ T m n),
    gWith (fun G => unboundedNonsolvableSixFactorClass a Q m n G ∧ ¬ AffordableActualBinaryProfile m n G) n) ≤ K * g (2 ^ m)

open Classical in
/-- The same eventual comparison may discard both the prescribed order family and every affordable actual canonical quotient. -/
theorem exists_odd_part_cutoff_after_orders_and_actual_profiles (T : ℕ → ℕ → Prop)
    (hT : ∀ L, ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with T m n, g n) ≤ g (2 ^ m)) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideActualProfilesAt T b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  classical
  obtain ⟨b, hb, hs⟩ := exists_odd_part_cutoff_after_negligible_orders T hT
  refine ⟨b, hb, ?_⟩
  intro a Q K hother
  let k := 8 * (K + 1)
  apply hs a Q (2 * K + 1)
  filter_upwards [hother, eventually_mul_sum_actual_binary_profile_le powerUpperBound_effective (2 * k)] with m hm ht
  let S := (eventualRemainderAfterSolvableOrders m).filter (fun n => b m < oddPart n ∧ ¬ T m n)
  let P := unboundedNonsolvableSixFactorClass (a m) Q m
  let F := AffordableActualBinaryProfile m
  let R (n : ℕ) (G : FiniteGrp.{0}) := P n G ∧ ¬ F n G
  have hrow (n : ℕ) : gWith (P n) n ≤ gWith (R n) n + gWith (F n) n := by
    let A : Fin 2 → FiniteGrp.{0} → Prop := ![R n, F n]
    have h := Higman.gWith_le_sum_of_order_cover A (n := n) (P := P n) (by
      intro G _ hp
      by_cases hf : F n G
      · exact ⟨1, hf⟩
      · exact ⟨0, hp, hf⟩)
    simpa [A, Fin.sum_univ_two] using h
  have hsum := sum_le_sum (s := S) (fun n _ => hrow n)
  rw [sum_add_distrib] at hsum
  have hsub : S ⊆ Ico 1 (2 ^ m) := (filter_subset _ _).trans (filter_subset _ _)
  have hc := (Nat.mul_le_mul_left (2 * k) (sum_le_sum_of_subset hsub (f := fun n => gWith (F n) n))).trans ht
  change k * (∑ n ∈ S, gWith (R n) n) ≤ K * g (2 ^ m) at hm
  change 8 * (2 * K + 1 + 1) * (∑ n ∈ S, gWith (P n) n) ≤ (2 * K + 1) * g (2 ^ m)
  rw [show 8 * (2 * K + 1 + 1) = 2 * k by dsimp [k]; ring]
  apply (Nat.mul_le_mul_left _ hsum).trans
  rw [Nat.mul_add]
  exact (Nat.add_le_add (show 2 * k * (∑ n ∈ S, gWith (R n) n) ≤ 2 * (K * g (2 ^ m)) by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm) hc).trans_eq (by ring)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_part_cutoff_after_orders_and_actual_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_after_orders_and_actual_profiles
