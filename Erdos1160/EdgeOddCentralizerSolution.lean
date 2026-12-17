module

public import Erdos1160.EdgeOddAutSolution
public import Erdos1160.EdgeOddCentralizerTail
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Ring

/-! # The nonsolvable remainder after counting arbitrary odd centralizers -/

@[expose] public section

open Filter Finset

namespace Erdos1160

open Classical in
/-- The remaining nonsolvable classes fall outside the low-rank odd centralizer census. -/
def MovingNonsolvableOutsideOddCentralizerAt (b : ℕ → ℕ) (a : ℕ → ℕ) (Q K m : ℕ) : Prop :=
  8 * (K + 1) * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter (fun n => b m < oddPart n ∧ ¬ VariableOddOrder m n),
    gWith (fun G => ((((((unboundedNonsolvableSixFactorClass a Q m n G ∧ ¬ AffordableActualBinaryProfile m n G) ∧
      ¬ OddHolomorphCoreClass m n G) ∧ ¬ BinaryLinearCoreClass m n G) ∧ ¬ BinaryCoreMixedActionClass m n G) ∧ ¬ OddCenterExtensionClass m n G) ∧ ¬ EdgeOddAutClass m n G) ∧ ¬ OddCentralizerEdgeClass m n G) n) ≤ K * g (2 ^ m)

open Classical in
private theorem exists_odd_part_cutoff_after_centralizer_class (F : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hbudget : ∀ (b : ℕ → ℕ), Tendsto b atTop atTop → ∀ L : ℕ,
      ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => b m < oddPart n),
        gWith (F m n) n) ≤ g (2 ^ m)) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop,
        8 * (K + 1) * (∑ n ∈ (eventualRemainderAfterSolvableOrders m).filter
          (fun n => b m < oddPart n ∧ ¬ VariableOddOrder m n),
          gWith (fun G => ((((((unboundedNonsolvableSixFactorClass (a m) Q m n G ∧
            ¬ AffordableActualBinaryProfile m n G) ∧ ¬ OddHolomorphCoreClass m n G) ∧
            ¬ BinaryLinearCoreClass m n G) ∧ ¬ BinaryCoreMixedActionClass m n G) ∧
            ¬ OddCenterExtensionClass m n G) ∧ ¬ EdgeOddAutClass m n G) ∧ ¬ F m n G) n) ≤ K * g (2 ^ m)) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  classical
  obtain ⟨b, hb, hs⟩ := exists_odd_part_cutoff_after_edge_odd_aut
  refine ⟨b, hb, ?_⟩
  intro a Q K hother
  let k := 8 * (K + 1)
  apply hs a Q (2 * K + 1)
  filter_upwards [hother, hbudget b hb (2*k)] with m hm ht
  let S := (eventualRemainderAfterSolvableOrders m).filter (fun n => b m < oddPart n ∧ ¬ VariableOddOrder m n)
  let P (n : ℕ) (G : FiniteGrp.{0}) :=
    (((((unboundedNonsolvableSixFactorClass (a m) Q m n G ∧ ¬ AffordableActualBinaryProfile m n G) ∧ ¬ OddHolomorphCoreClass m n G) ∧ ¬ BinaryLinearCoreClass m n G) ∧ ¬ BinaryCoreMixedActionClass m n G) ∧ ¬ OddCenterExtensionClass m n G) ∧ ¬ EdgeOddAutClass m n G
  let F := F m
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
  have hsub : S ⊆ (Ico 1 (2^m)).filter (fun n => b m < oddPart n) := by
    intro n hn
    obtain ⟨hn,hcut,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,hcut⟩
  have hc := (Nat.mul_le_mul_left (2 * k) (sum_le_sum_of_subset hsub (f := fun n => gWith (F n) n))).trans ht
  change k * (∑ n ∈ S, gWith (R n) n) ≤ K * g (2 ^ m) at hm
  change 8 * (2 * K + 1 + 1) * (∑ n ∈ S, gWith (P n) n) ≤ (2 * K + 1) * g (2 ^ m)
  rw [show 8 * (2 * K + 1 + 1) = 2 * k by dsimp [k]; ring]
  apply (Nat.mul_le_mul_left _ hsum).trans
  rw [Nat.mul_add]
  exact (Nat.add_le_add (show 2 * k * (∑ n ∈ S, gWith (R n) n) ≤ 2 * (K * g (2 ^ m)) by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm) hc).trans_eq (by ring)

open Classical in
/-- The strict eventual comparison follows from the classes outside the odd centralizer census beyond a diverging odd cutoff. -/
theorem exists_odd_part_cutoff_after_odd_centralizers :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideOddCentralizerAt b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  exact exists_odd_part_cutoff_after_centralizer_class OddCentralizerEdgeClass
    (eventually_mul_sum_oddCentralizerEdge_le powerUpperBound_effective)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_part_cutoff_after_odd_centralizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_after_odd_centralizers
