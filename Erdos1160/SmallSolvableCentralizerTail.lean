module

public import Erdos1160.EdgeOddCentralizerTail
public import Erdos1160.SmallSolvableCentralizerCoverage
public import Erdos1160.CentralizerTypeCubicBound
import all Erdos1160.EdgeOddCentralizerTail
import OddOrder.FeitThompson

/-! # The moving tail for bounded centralizer types -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The actual centralizer type, its order, and the terminal rank fit the row budget. -/
def SmallCentralizerEdgeClass (A : ℕ → FiniteGrp.{0} → Prop) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := n.factorization 2
  let s := (oddPart n).log2 + 1
  ∃ P : Sylow 2 G, A s (FiniteGrp.of (binaryCoreCentralizerImage P)) ∧
    Nat.card (binaryCoreCentralizerImage P) ≤ 2 ^ s ∧
    edgeOddCentralizerCost a s (Group.rank (G ⧸ P.normalCore)) ≤ edgeOddAutBudget a m

abbrev SmallSolvableCentralizerEdgeClass := SmallCentralizerEdgeClass (fun _ W => Group.IsSolvable W)

abbrev SmallCubicCentralizerEdgeClass := SmallCentralizerEdgeClass CentralizerTypeWithinCubicBudget

/-- The cubic class covers every solvable centralizer already counted in the rank window. -/
theorem smallCubicCentralizerEdgeClass_of_smallSolvable {m n : ℕ} {G : FiniteGrp.{0}}
    (h : SmallSolvableCentralizerEdgeClass m n G) : SmallCubicCentralizerEdgeClass m n G := by
  obtain ⟨P, hsolvable, hw, hr⟩ := h
  exact ⟨P, Or.inl hsolvable, hw, hr⟩

/-- An affordable regular action may account for the centralizer without a solvability assumption. -/
theorem smallCubicCentralizerEdgeClass_of_regular_budget {m n : ℕ} {G : FiniteGrp.{0}}
    (P : Sylow 2 G) (hn : 0 < n) (hnm : n < 2 ^ m)
    (hw : Nat.card (binaryCoreCentralizerImage P) ≤ 2 ^ ((oddPart n).log2 + 1))
    (hcost : let w := Nat.card (binaryCoreCentralizerImage P)
             let s := (oddPart n).log2 + 1
             Nat.clog 2 w * w * w.primeFactorsList.length ≤ s ^ 3 + 2 * s)
    (ht : 1024 ≤ m - (n.factorization 2 + 1)) (ha : 16 * (m - (n.factorization 2 + 1) + 1) ≤ n.factorization 2)
    (hr : 5 * Group.rank (G ⧸ P.normalCore) ≤ m - (n.factorization 2 + 1)) :
    SmallCubicCentralizerEdgeClass m n G :=
  ⟨P, Or.inr hcost, hw, edgeOddCentralizerCost_le_of_rank_window hn hnm ht ha hr⟩

/-- The order bound permits the same terminal rank window for both parities. -/
theorem smallSolvableCentralizerEdgeClass_of_rank_window {m n : ℕ} {G : FiniteGrp.{0}}
    (P : Sylow 2 G) (hn : 0 < n) (hnm : n < 2 ^ m)
    (hsolvable : Group.IsSolvable (binaryCoreCentralizerImage P))
    (hw : Nat.card (binaryCoreCentralizerImage P) ≤ 2 ^ ((oddPart n).log2 + 1))
    (ht : 1024 ≤ m - (n.factorization 2 + 1)) (ha : 16 * (m - (n.factorization 2 + 1) + 1) ≤ n.factorization 2)
    (hr : 5 * Group.rank (G ⧸ P.normalCore) ≤ m - (n.factorization 2 + 1)) :
    SmallSolvableCentralizerEdgeClass m n G :=
  ⟨P, hsolvable, hw, edgeOddCentralizerCost_le_of_rank_window hn hnm ht ha hr⟩

/-- Every previously counted odd centralizer lies in the bounded solvable class. -/
theorem smallSolvableCentralizerEdgeClass_of_odd {m n : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G = n)
    (h : OddCentralizerEdgeClass m n G) : SmallSolvableCentralizerEdgeClass m n G := by
  obtain ⟨P, ho, hr⟩ := h
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  have hdiv : Nat.card W ∣ n :=
    W.card_subgroup_dvd_card.trans ((K.index_eq_card ▸ K.index_dvd_card).trans (dvd_of_eq hG))
  have hw : Nat.card W ∣ oddPart n := by
    apply ((Nat.coprime_two_right.mpr ho).pow_right (n.factorization 2)).dvd_of_dvd_mul_left
    rwa [two_pow_mul_oddPart]
  have hq := odd_oddPart (hG ▸ Nat.card_pos.ne')
  exact ⟨P, OddOrder.feitThompson ho, (Nat.le_of_dvd hq.pos hw).trans (Nat.lt_log2_self (n := oddPart n)).le, hr⟩

private theorem gWith_smallCentralizerLift_le (A : FiniteGrp.{0} → Prop)
    {a q s R : ℕ} (hq : Odd q) (hs : q ≤ 2 ^ s)
    (hcount : ∀ w, 0 < w → w ≤ 2 ^ s → gWith A w ≤ 2 ^ (s ^ 3 + 2 * s)) :
    gWith (HasBinaryCoreTerminalIn (HasSmallCentralizerTerminal A a s R)) (2 ^ a * q) ≤
      g (2 ^ a) * 2 ^ edgeOddCentralizerCost a s R := by
  apply gWith_centralizerLift_le_of_census hq hs
  intro u _
  apply gWith_smallCentralizerTerminal_le A (Nat.mul_pos (Nat.two_pow_pos _) hq.pos) _ hcount
  rwa [oddPart, Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat]

private theorem smallCentralizerEdge_row_le (A : ℕ → FiniteGrp.{0} → Prop) {m n : ℕ}
    (hn : 0 < n) (hpos : gWith (SmallCentralizerEdgeClass A m n) n ≠ 0)
    (hcount : ∀ s w, 0 < w → w ≤ 2 ^ s → gWith (A s) w ≤ 2 ^ (s ^ 3 + 2 * s)) :
    let a := n.factorization 2
    gWith (SmallCentralizerEdgeClass A m n) n ≤ g (2 ^ a) * 2 ^ edgeOddAutBudget a m ∧
      0 < edgeOddAutBudget a m := by
  let s := (oddPart n).log2 + 1
  apply centralizerEdgeRow_le (SmallCentralizerEdgeClass A m n)
    (HasSmallCentralizerTerminal (A s) (n.factorization 2) s) hpos
  · rintro G hG ⟨P, hA, hw, hr⟩
    exact ⟨Group.rank (G ⧸ P.normalCore), hr, fun R hR =>
      hasSmallCentralizerTerminal_of_card_le (A s) P hG hA hw hR⟩
  · intro R
    have h := gWith_smallCentralizerLift_le (A s) (a := n.factorization 2) (R := R)
      (odd_oddPart hn.ne') (Nat.lt_log2_self (n := oddPart n)).le (hcount s)
    simpa only [two_pow_mul_oddPart] using h

/-- A shared type bound gives the same moving-tail allowance at every bounded order. -/
theorem eventually_mul_sum_smallCentralizerEdge_le (A : ℕ → FiniteGrp.{0} → Prop)
    (hcount : ∀ s w, 0 < w → w ≤ 2 ^ s → gWith (A s) w ≤ 2 ^ (s ^ 3 + 2 * s))
    {M C : ℕ} (hpower : PowerUpperBound M C) (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => b m < oddPart n),
      gWith (SmallCentralizerEdgeClass A m n) n) ≤ g (2 ^ m) :=
  eventually_mul_sum_edgeCentralizer_le_of_count hpower b hb L
    (fun m n => gWith (SmallCentralizerEdgeClass A m n) n)
    (fun _ _ hn hpos => smallCentralizerEdge_row_le A hn hpos hcount)

/-- Bounded solvable centralizers contribute a negligible sum on every moving odd-part tail. -/
theorem eventually_mul_sum_smallSolvableCentralizerEdge_le {M C : ℕ} (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => b m < oddPart n),
      gWith (SmallSolvableCentralizerEdgeClass m n) n) ≤ g (2 ^ m) :=
  eventually_mul_sum_smallCentralizerEdge_le (fun _ W => Group.IsSolvable W)
    (fun _ _ hw hw' => gWith_solvable_le_binary_cubic_of_order_le hw hw') hpower b hb L

/-- Regular and solvable centralizers together fit the same moving-tail allowance. -/
theorem eventually_mul_sum_smallCubicCentralizerEdge_le {M C : ℕ} (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => b m < oddPart n),
      gWith (SmallCubicCentralizerEdgeClass m n) n) ≤ g (2 ^ m) :=
  eventually_mul_sum_smallCentralizerEdge_le CentralizerTypeWithinCubicBudget
    (fun _ _ hw hw' => gWith_centralizerTypeWithinCubicBudget_le hw hw') hpower b hb L

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_smallSolvableCentralizerEdge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_smallSolvableCentralizerEdge_le

/-- info: 'Erdos1160.eventually_mul_sum_smallCubicCentralizerEdge_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_smallCubicCentralizerEdge_le
