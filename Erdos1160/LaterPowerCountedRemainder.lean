module

public import Erdos1160.LaterPowerCumulativePrefix
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Reduction

/-! # Removing a counted family from the later-power strict remainder -/

public section

open Finset

namespace Erdos1160

open Classical in
/-- The strict narrowed remainder with one part in 1024 reserved for a family
whose weighted count is supplied separately. -/
def NarrowedLargeOddPartAfterFamilyAt (F : ℕ → FiniteGrp.{0} → Prop) (m : ℕ) : Prop :=
  1024 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ PrimeThreeModFourEvenOrder n,
    gWith (fun G => (¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
      ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G) ∧ ¬ F n G) n) ≤ 127*g (2^m)

/-- A proved whole-order count can be charged once in the narrowed remainder. -/
theorem narrowedLargeOddPartRemainder_of_counted_family {m : ℕ} (F : ℕ → FiniteGrp.{0} → Prop)
    (hcount : 1024*(∑ n ∈ Ico 1 (2^m), gWith (F n) n) ≤ g (2^m))
    (hout : NarrowedLargeOddPartAfterFamilyAt F m) :
    NarrowedLargeOddPartRemainderAt m := by
  classical
  let I := Ico 1 (2^m)
  let S := I.filter (fun n => 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ PrimeThreeModFourEvenOrder n)
  let R (n : ℕ) (G : FiniteGrp.{0}) := ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
    ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G
  let A (n : ℕ) (G : FiniteGrp.{0}) := R n G ∧ ¬ F n G
  have hrow (n : ℕ) : gWith (R n) n ≤ gWith (A n) n + gWith (F n) n := by
    let P : Fin 2 → FiniteGrp.{0} → Prop := ![A n,F n]
    have h := Higman.gWith_le_sum_of_order_cover P (n := n) (P := R n) (by
      intro G _ hG
      by_cases hF : F n G
      · exact ⟨1,hF⟩
      · exact ⟨0,hG,hF⟩)
    simpa [P,Fin.sum_univ_two] using h
  have hsum := Nat.mul_le_mul_left 1024 (sum_le_sum (s := S) (fun n _ => hrow n))
  rw [sum_add_distrib,Nat.mul_add] at hsum
  have hSI : S ⊆ I := filter_subset _ _
  have hF := (Nat.mul_le_mul_left 1024 (sum_le_sum_of_subset hSI
    (f := fun n => gWith (F n) n))).trans hcount
  change 1024*(∑ n ∈ S, gWith (A n) n) ≤ 127*g (2^m) at hout
  change 8*(∑ n ∈ S, gWith (R n) n) ≤ g (2^m)
  apply Nat.le_of_mul_le_mul_left (c := 128) _ (by decide)
  rw [← Nat.mul_assoc]
  exact hsum.trans ((Nat.add_le_add hout hF).trans_eq (by omega))

/-- The later power bound, a finite prefix, and a weighted complement suffice
for strict cumulative comparison from exponent seven. The counted family
at each step can use the earlier cumulative comparisons. -/
theorem sum_from_seven_of_later_power_and_counted_remainders_of_prefix {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hT : max 257 M+7 ≤ T)
    (hM : 56*M ≤ 55*T) (hseed : FiniteCumulative T)
    (F : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcount : ∀ m, T ≤ m → FiniteCumulative m →
      1024*(∑ n ∈ Ico 1 (2^m), gWith (F m n) n) ≤ g (2^m))
    (hout : ∀ m, T ≤ m → FiniteCumulative m → NarrowedLargeOddPartAfterFamilyAt (F m) m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_narrowed_remainder hpower hC hT hM hseed fun m hm hp =>
    narrowedLargeOddPartRemainder_of_counted_family (F m)
      (hcount m hm hp) (hout m hm hp)

/-- The later power bound, a finite prefix, and a weighted complement suffice
for strict cumulative comparison from exponent seven. The counted family
at each step can use the earlier pointwise comparisons. -/
theorem sum_from_seven_of_later_power_and_counted_remainders {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hT : max 257 M+7 ≤ T)
    (hM : 56*M ≤ 55*T) (hseed : FiniteCumulative T)
    (F : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcount : ∀ m, T ≤ m → FinitePointwise m →
      1024*(∑ n ∈ Ico 1 (2^m), gWith (F m n) n) ≤ g (2^m))
    (hout : ∀ m, T ≤ m → FiniteCumulative m → NarrowedLargeOddPartAfterFamilyAt (F m) m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_counted_remainders_of_prefix hpower hC hT hM hseed F
    (fun m hm hp => hcount m hm (finitePointwise_of_finiteCumulative hp)) hout

end Erdos1160

/-- info: 'Erdos1160.sum_from_seven_of_later_power_and_counted_remainders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_later_power_and_counted_remainders

/-- info: 'Erdos1160.sum_from_seven_of_later_power_and_counted_remainders_of_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_later_power_and_counted_remainders_of_prefix
