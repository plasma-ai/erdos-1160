module

public import Erdos1160.HigmanSimsFrattiniParityDigits
public import Erdos1160.HigmanSimsFrattiniWedgeExponent
public import Erdos1160.HigmanSimsVariableWedgeLeastCore
import all Erdos1160.HigmanSimsFirstHeightBudget

/-!
# Counting groups using the parity of the first commutator table
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {R : Type} [Group R] [Finite R]

private theorem card_simsLeadingSlices_le_of_parity (Z : P.Witness R) [Group.IsNilpotent R]
    (T : Set (SimsFirstBinaryTable P.layout)) (qualifies : ∀ {G : Type} [Group G] [Finite G],
      SimsStoredWeightChart G P.layout (List.finRange P.size) → Prop)
    (hT : ∀ X : SimsCurrentWitness P.sites Z.chart 0, qualifies X.chart → X.chart.firstBinaryTable ∈ T) :
    Nat.card (SimsRealizedLeadingSlicesMatching P.sites Z.chart qualifies) ≤ Nat.card T *
      2^((P.height 2-P.layout.layerSize 2)*((P.layout.layerSize 1).choose 2-P.layout.layerSize 2)+
        P.sites.leadingTailCost P.radixExponent) := by
  classical
  let M := SimsRealizedLeadingSlicesMatching P.sites Z.chart qualifies
  let A := P.sites.Mixed → SimsCurrentDigits Z.chart.actual 3
  let H := (p : SimsCurrentSites.Higher P.layout) →
    Fin P.coreSize → SimsCurrentDigits Z.chart.actual (P.layout.weight p.val+1)
  let U (x : M) := Classical.choose x.property
  have hu (x : M) : (U x).val.slice=x.val := Classical.choose_spec x.property
  let key (x : M) : T × SimsFirstHighDigits P × A × H :=
    (⟨(U x).val.chart.firstBinaryTable,hT _ (U x).property⟩,(U x).val.firstHighDigits Z,
      (U x).val.inside.2.1,(U x).val.inside.2.2)
  have hinj : Function.Injective key := by
    intro x y he
    have hlo := congrArg (fun k : T × SimsFirstHighDigits P × A × H => k.1.val) he
    have hhi := congrArg (fun k : T × SimsFirstHighDigits P × A × H => k.2.1) he
    have digits := (U x).val.firstDigits_eq_of_parity_highDigits Z (U y).val hlo hhi
    have paid : (U x).val.inside=(U y).val.inside := by
      refine Prod.ext ?_ (congrArg (fun k : T × SimsFirstHighDigits P × A × H => k.2.2) he)
      funext i t
      exact Fin.ext (digits _ _ i.val.val.property t)
    have outside : (U x).val.leadingOutside=(U y).val.leadingOutside := by
      funext o
      exact ((U x).val.leadingOutside_eq_iff (U y).val o).mpr (digits _ _ o.property)
    apply Subtype.ext
    rw [← hu x,← hu y]
    funext p q hpq t
    exact Fin.ext ((U x).val.leadingBracket_eq_of_paid (U y).val paid outside p q hpq _
      (P.layout.locate_weight _ t))
  refine (Nat.card_le_card_of_injective key hinj).trans_eq ?_
  have hh (p : SimsCurrentSites.Higher P.layout) : Nat.card (Fin P.coreSize →
      SimsCurrentDigits Z.chart.actual (P.layout.weight p.val+1)) =
      2^((∑ t, P.radixExponent (P.layout.weight p.val+1) t)*P.coreSize) := by
    rw [Nat.card_fun,Nat.card_fin,card_simsCurrentDigits Z.chart.actual (Nat.succ_pos _),Z.radix,pow_mul]
  have hH : Nat.card H = 2^(P.sites.higherLeadingCost P.radixExponent) := by
    dsimp only [H]
    rw [Nat.card_pi]
    simp only [hh,Finset.prod_pow_eq_pow_sum,SimsCurrentSites.higherLeadingCost]
  have hA : Nat.card A = 2^(P.height 3*Nat.card P.sites.Mixed) := by
    dsimp only [A]
    rw [Nat.card_fun,card_simsCurrentDigits Z.chart.actual (by decide : 0<3),Z.radix,← pow_mul]
    rfl
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,card_simsFirstHighDigits,hA,hH,← pow_add,← pow_add,
    P.sites.card_mixed]
  rfl

/-- A fixed power array pays once for the high bits in the free leading
columns. The variable wedges describe their parity table. -/
theorem gWith_simsVariableWedgeParityProfilePower_le [Group.IsNilpotent R] (V : P.Witness R) (q l : ℕ) :
    let r := P.layout.layerSize 2
    let D := (P.layout.layerSize 1).choose 2
    gWith (fun G => ∃ W : P.Witness G, W.chart.power=V.chart.power ∧
      HasSimsVariableWedgeLeadingSpan W.chart.firstBinaryTable q l) (2^m) ≤
      2^((r^2+2*l*P.layout.layerSize 1*q+(r-q)*D) + ((P.height 2-r)*(D-r)+
        P.sites.leadingTailCost P.radixExponent + ∑ j ∈ Finset.range (c-2), P.sites.positiveExcessCost V.chart.actual (j+1))) := by
  intro r D
  let T : Set (SimsFirstBinaryTable P.layout) := {A | HasSimsVariableWedgeLeadingSpan A q l}
  let qualifies {G : Type} [Group G] [Finite G]
      (X : SimsStoredWeightChart G P.layout (List.finRange P.size)) :=
    X.firstBinaryTable ∈ T ∧ ∀ u, 0<u → P.sites.breadth X.actual u = P.breadth u
  let anchor : SimsCurrentWitness P.sites V.chart 0 :=
    { carrier := R
      chart := V.chart
      prior := SimsStoredChartPrefix.zero_of_blocks_power (fun _ _ _ => rfl) rfl
      boundedPower := V.boundedPower
      bounded := fun p q _ => V.boundedBracket p q
      second := V.second
      third := V.third }
  refine (gWith_le_simsRestrictedLeading_of_cover (@qualifies) _ _
    (card_simsLeadingSlices_le_of_parity V T (@qualifies) (fun _ h => h.1))
    P.breadth (fun _ h => h.2) anchor V.breadth _ c P.2.1.val.property ?_).trans ?_
  · rintro G _ ⟨W,hpower,htable⟩
    have hpre : SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup P.layout.weight+1) 0 :=
      SimsStoredChartPrefix.zero_of_blocks_power
        (fun j _ _ => congrArg List.ofFn (congrFun (W.radix.trans V.radix.symm) j)) hpower
    exact ⟨W.chart,hpre,W.boundedPower,fun p q _ => W.boundedBracket p q,W.second,W.third,htable,W.breadth⟩
  · exact (Nat.mul_le_mul_right _ (card_simsVariableWedgeLeadingMatrices_le (P.layout.layerSize 1) r q l)).trans_eq
      (pow_add _ _ _).symm

/-- The variable-wedge bound allows all ordinary radices, paying only the
upper bits of each free first-table column. -/
theorem gWith_simsVariableWedgeParityOuterProfile_le (V : P.Witness R) (q l : ℕ) :
    let r := P.layout.layerSize 2
    gWith (fun G => ∃ W : P.Witness G, HasSimsVariableWedgeLeadingSpan W.chart.firstBinaryTable q l) (2^m) ≤
      2^(simsPowerArrayExponent P.layout P.radixExponent c+
        (V.decomposableBracketExponent q+2*l*d*q+(P.height 2-r)*(d.choose 2-r))) := by
  intro r
  apply gWith_simsOuterProfilePowerUnion_le P (fun _ W => HasSimsVariableWedgeLeadingSpan W.chart.firstBinaryTable q l)
  intro G hG W _
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  rw [← W.decomposableBracketExponent_eq V q]
  refine (gWith_simsVariableWedgeParityProfilePower_le W q l).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  unfold SimsOuterProfile.Witness.decomposableBracketExponent
  rw [P.2.1.property]
  nlinarith only [Nat.zero_le (2*d*q)]

/-- The high second-layer digits and all higher first-table digits use
disjoint parts of the same order complement. -/
theorem SimsOuterProfile.Witness.decomposableBracketExponent_add_highDigits_le
    {G : Type*} [Group G] [Finite G] (W : P.Witness G) (q : ℕ) (hc : 3 ≤ c) :
    let r := P.layout.layerSize 2
    let H := m-d-r
    let s := P.coreSize
    let D := d.choose 2
    W.decomposableBracketExponent q + (P.height 2-r)*(D-r) ≤
      (r-q)*D+r^2+2*d*q+H*(D-r)+Nat.card P.sites.Mixed*H+s*(H^2/2) := by
  intro r H s D
  have hsp := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  have hboth : P.height 2-r+P.tailHeight ≤ H := by dsimp only [H,r]; omega
  have hH : P.tailHeight ≤ H := by omega
  have hp : P.higherPairs ≤ H^2/2 := (simsHigherHeightPairs_le_half P.height c).trans
    (Nat.div_le_div_right (Nat.pow_le_pow_left hH 2))
  have hbase := W.decomposableBracketExponent_le_tailPairs q
  change W.decomposableBracketExponent q ≤ (r-q)*D+r^2+2*d*q+
    P.tailHeight*(D-r)+Nat.card P.sites.Mixed*P.tailHeight+s*P.higherPairs at hbase
  have hfree := Nat.mul_le_mul_right (D-r) hboth
  rw [Nat.add_mul] at hfree
  have hmix := Nat.mul_le_mul_left (Nat.card P.sites.Mixed) hH
  have hpairs := Nat.mul_le_mul_left s hp
  omega

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsVariableWedgeParityOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsVariableWedgeParityOuterProfile_le
