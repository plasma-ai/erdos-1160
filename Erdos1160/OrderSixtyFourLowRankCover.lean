module

public import Erdos1160.CentralTwoSplitRank
public import Erdos1160.IndexedCentralTwoForwardCover
public import Erdos1160.OrderSixtyFourColumns
public import Erdos1160.OrderSixtyFourFrattiniQuotient
public import Erdos1160.OrderSixtyFourOrbitCertificates
public import Erdos1160.OrderThirtyTwoRankCover

import Mathlib.Tactic.FinCases

/-!
# Order-sixty-four covers from non-elementary quotients

The central Frattini quotient supplies an order-thirty-two chart of the
same rank. Its normalized factor set reaches a nonsplit orbit root.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- The valid normalized cocycles represented by a free assignment. -/
def OrderSixtyFourRealizes (i : Fin 90) (x : Fin (order64OrbitChart i).forest.stateCount)
    (f : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2) : Prop :=
  f = order64DecodedCocycle i x.val ∧ (order64GeneratorWords i).ColumnsNormalized f

/-- Forward moves preserve realized cocycles up to central extension transport. -/
def OrderSixtyFourForwardMoves : Prop :=
  ∀ (i : Fin 90) (g : ℕ) (x y : Fin (order64OrbitChart i).forest.stateCount),
    g < (order64OrbitChart i).forest.generatorCount → (order64OrbitChart i).step g x.val = y.val →
    ∀ f, IsCentralTwoCocycle f → OrderSixtyFourRealizes i x f →
      ∃ f', IsCentralTwoCocycle f' ∧ OrderSixtyFourRealizes i y f' ∧
        ∃ (a : OrderSixtyFourParent i ≃* OrderSixtyFourParent i) (u : OrderSixtyFourParent i → ZMod 2),
          CentralTwoTransport a f' f u

/-- Every normalized cocycle on a quotient occurs at a free assignment. -/
def OrderSixtyFourCocycleCompleteness : Prop :=
  ∀ (i : Fin 90) (c : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2),
    IsCentralTwoCocycle c → (order64GeneratorWords i).ColumnsNormalized c →
      ∃ k : Fin (2 ^ (order64CocycleChart i).basis.length), c = order64DecodedCocycle i k.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem order64_parent_rows_cover : ∀ j : Fin 95,
    let R := orderThirtyTwoRankChart j
    (R.rank ≤ 3 ∨ R.rank = 4 ∧ R.parent = 7) → ∃ i : Fin 90, order64ParentIndex i = j := by
  decide +kernel

private theorem order64_coefficient_count (i : Fin 90) :
    (order64OrbitChart i).coefficientCount = (order64CocycleChart i).basis.length := by
  fin_cases i <;> decide +kernel

/-- The forest and the echelon chart index the same assignments. -/
theorem order64OrbitChart_state_count (i : Fin 90) :
    (order64OrbitChart i).forest.stateCount = 2 ^ (order64CocycleChart i).basis.length := by
  rw [(order64OrbitChart_dimensions i).1, order64_coefficient_count]

private def order64RootTotal (d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 90)).filter (fun i => order64ChartRank i = d)).sum
    (fun i => (order64OrbitChart i).nonsplitRoots.length)

private theorem order_sixty_four_rank_le_roots (hComplete : OrderSixtyFourCocycleCompleteness)
    (hm : OrderSixtyFourForwardMoves) (d : ℕ) (hd : d ≤ 4) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = d) 64 ≤ order64RootTotal d := by
  let pred := fun G : FiniteGrp.{0} => Group.rank G = d
  let S := classesWith pred 64
  let I := {i : Fin 90 // order64ChartRank i = d}
  let Q (i : I) := OrderSixtyFourParent i.val
  let (i : I) : Group (Q i) := inferInstanceAs (Group (OrderSixtyFourParent i.val))
  let (i : I) : Finite (Q i) := inferInstanceAs (Finite (OrderSixtyFourParent i.val))
  change S.ncard ≤ order64RootTotal d
  calc
    S.ncard ≤ ∑ i : I, (order64OrbitChart i.val).nonsplitRoots.length := ?_
    _ = order64RootTotal d := by
      unfold order64RootTotal
      exact (Finset.sum_subtype (p := fun i : Fin 90 => order64ChartRank i = d)
        (Finset.univ.filter (fun i => order64ChartRank i = d)) (fun _ => by simp)
        (fun i => (order64OrbitChart i).nonsplitRoots.length)).symm
  refine centralTwo_classes_ncard_le_indexed_forward_roots Q
    (fun i => (order64OrbitChart i.val).forest) S (classesWith_finite pred 64)
    (fun i => (order64OrbitChart i.val).nonsplitRoots) (fun i => (order64OrbitChart i.val).root)
    (fun i => (order64OrbitChart i.val).step) (fun i => OrderSixtyFourRealizes i.val)
    (fun i => hm i.val) ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [(order64OrbitChart_dimensions i.val).2.2]
    decide
  · intro i
    exact order64OrbitChart_checks i.val
  · intro i x f hf hx hreal hs
    change (order64OrbitChart i.val).root x.val = true at hx
    simp only [OrderSixtyFourOrbitChart.root, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hx
    obtain hzero | hroot := hx
    · have hfzero : f = 0 := hreal.1.trans (hzero.symm ▸ order64DecodedCocycle_zero i.val)
      subst f
      obtain ⟨G, ⟨_, hG⟩, hcls⟩ := hs
      obtain ⟨e⟩ := (cls_eq_iff _ _).mp hcls
      have hr : Group.rank (centralTwoModel (0 : Q i → Q i → ZMod 2) hf) = d :=
        (Group.rank_congr e).symm.trans hG
      have hQ : IsPGroup 2 (Q i) := IsPGroup.of_card (n := 5)
        (by simpa using Nat.card_congr (order64ParentEquiv i.val))
      have hrQ : Group.rank (Q i) = d :=
        (orderThirtyTwoRankModel_rank (order64ParentIndex i.val)).trans i.property
      have hsplit := centralTwoModel_rank_zero_ge hQ hf
      omega
    · exact hroot
  · intro i x f g _ _ hf hg
    exact hf.1.trans hg.1.symm
  · rintro _ ⟨G, ⟨hG, hr⟩, rfl⟩
    obtain ⟨Z, hcenter, hZ, _, hcard, hRank⟩ :=
      order_sixty_four_central_frattini_quotient hG (hr.trans_le hd)
    let : Z.Normal := Subgroup.normal_of_le_center hcenter
    obtain ⟨j, hj, hjeligible, ⟨v⟩⟩ := order_thirty_two_low_rank_chart_cover (G ⧸ Z) hcard
      (hRank.trans_le (hr.trans_le hd))
    obtain ⟨i, hi⟩ := order64_parent_rows_cover j hjeligible
    have hiRank : order64ChartRank i = d := by
      rw [order64ChartRank, hi, hj, hRank, hr]
    let a : I := ⟨i, hiRank⟩
    have v' : G ⧸ Z ≃* OrderSixtyFourParent i := by
      change G ⧸ Z ≃* OrderThirtyTwoRankModel (order64ParentIndex i)
      rw [hi]
      exact v
    let E := centralTwoExtensionOfQuotient Z hZ v'
    have hE : E.inl.range ≤ Subgroup.center G := by
      rw [centralTwoExtensionOfQuotient_range]
      exact hcenter
    obtain ⟨f, hf, hn, e, _⟩ := (order64GeneratorWords i).exists_normalized_coordinates E hE
    obtain ⟨k, hk⟩ := hComplete i f hf hn
    let x : Fin (order64OrbitChart i).forest.stateCount := ⟨k.val, by
      rw [order64OrbitChart_state_count]
      exact k.isLt⟩
    exact ⟨a, x, f, hf, ⟨hk, hn⟩, (cls_eq_iff _ _).2 ⟨e⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- The middle generator ranks are bounded by the checked nonsplit roots. -/
theorem order_sixty_four_middle_rank_caps_of_forward_moves (hComplete : OrderSixtyFourCocycleCompleteness)
    (hm : OrderSixtyFourForwardMoves) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 64 ≤ 205 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 64 ≤ 717 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 64 ≤ 137 := by
  exact ⟨(order_sixty_four_rank_le_roots hComplete hm 2 (by decide)).trans_eq (by decide +kernel),
    (order_sixty_four_rank_le_roots hComplete hm 3 (by decide)).trans_eq (by decide +kernel),
    (order_sixty_four_rank_le_roots hComplete hm 4 (by decide)).trans_eq (by decide +kernel)⟩

end Erdos1160

/-- info: 'Erdos1160.order_sixty_four_middle_rank_caps_of_forward_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_sixty_four_middle_rank_caps_of_forward_moves
