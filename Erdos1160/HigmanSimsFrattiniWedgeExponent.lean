module

public import Erdos1160.HigmanSimsFrattiniLeading
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsDecomposableHeightBudget

/-!
# Variable-wedge costs at arbitrary first height
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G] (W : P.Witness G)

/-- The variable-wedge rows use the selected positions at weight two and
the strict height pairs above weight two. -/
theorem SimsOuterProfile.Witness.decomposableBracketExponent_le_tailPairs (q : ℕ) :
    let r := P.layout.layerSize 2
    let H := P.tailHeight
    let s := P.coreSize
    let D := d.choose 2
    W.decomposableBracketExponent q ≤ (r - q) * D + r ^ 2 + 2 * d * q +
      H * (D - r) + Nat.card P.sites.Mixed * H + s * ∑ i ∈ Finset.Icc 3 c, P.height i * ∑ j ∈ Finset.Ioc i c, P.height j := by
  classical
  intro r H s D
  let I := Finset.Icc 3 c
  let J := Finset.range (c - 2)
  let F := Nat.card P.sites.Mixed
  let w := fun p : SimsCurrentSites.Higher P.layout => P.layout.weight p.val
  have hH : (∑ i ∈ I, P.height i) = H := rfl
  have hfirst : (∑ j ∈ J, P.height (2 + (j + 1))) ≤ H := by
    simpa only [show ∀ j : ℕ, 2 + (j + 1) = 3 + j by omega] using (shifted_height_le P 3 (c - 2)).trans_eq hH
  have hmixed : P.height 3 + (∑ j ∈ J, P.height (3 + (j + 1))) ≤ H :=
    (height_add_shifted_le P 3 (c - 2)).trans_eq hH
  have hrow (i : ℕ) : P.height (i + 1) + (∑ j ∈ J, P.height (i + 1 + (j + 1))) ≤
      ∑ t ∈ Finset.Ioc i c, P.height t := by
    simpa only [Finset.Icc_add_one_left_eq_Ioc] using height_add_shifted_le P (i + 1) (c - 2)
  have hhigher :
      (∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1) * s) +
        (∑ j ∈ J, ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) ≤
        s * ∑ i ∈ I, P.height i * ∑ t ∈ Finset.Ioc i c, P.height t := by
    rw [Finset.sum_comm (s := J), ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ p : SimsCurrentSites.Higher P.layout, (∑ t ∈ Finset.Ioc (w p) c, P.height t) * s := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.sum_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (hrow (w p))
      _ = ∑ i ∈ I, P.layout.layerSize i * ((∑ t ∈ Finset.Ioc i c, P.height t) * s) :=
        SimsCurrentSites.sum_higher_by_weight c P.2.1.val.property (fun i => (∑ t ∈ Finset.Ioc i c, P.height t) * s)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hsize : P.layout.layerSize i ≤ P.height i := calc
          _ = ∑ _j : Fin (P.layout.layerSize i), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun j _ => P.1.one_le_blocksFun (P.layout.locate i j)
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_right ((∑ t ∈ Finset.Ioc i c, P.height t) * s) hsize
  have hx (j : ℕ) : P.sites.positiveExcessCost W.chart.actual (j + 1) ≤
      P.height (2 + (j + 1)) * (D - r) + (P.height (3 + (j + 1)) * F +
        ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1 + (j + 1)) * s) := by
    have he := P.sites.positiveExcessCost_add_credit W.chart.actual (j + 1)
    dsimp only at he
    rw [W.radix, P.2.1.property, ← P.sites.card_mixed] at he
    exact (Nat.le_add_right _ _).trans_eq he
  have hxsum := Finset.sum_le_sum (s := J) (fun j _ => hx j)
  simp only [Finset.sum_add_distrib] at hxsum
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hxsum
  have hlead : P.sites.leadingTailCost P.radixExponent =
      P.height 3 * F + ∑ p : SimsCurrentSites.Higher P.layout, P.height (w p + 1) * s := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    rfl
  have hA := Nat.mul_le_mul_right (D - r) hfirst
  have hB := Nat.mul_le_mul_right F hmixed
  rw [Nat.add_mul,Nat.mul_comm H] at hB

  unfold decomposableBracketExponent
  dsimp only
  rw [P.2.1.property, hlead]
  change r ^ 2 + 2 * d * q + (r - q) * D + _ ≤ _
  dsimp only [I, J] at hhigher hxsum hA hB
  change _ ≤ (r-q)*D+r^2+2*d*q+H*(D-r)+F*H+s*_
  omega


/-- Replacing the exact height above weight two by the available order
complement gives a rank bound valid for arbitrary radix exponents. -/
theorem SimsOuterProfile.Witness.decomposableBracketExponent_le_radixComplement (q : ℕ) (hc : 3 ≤ c) :
    let r := P.layout.layerSize 2
    let H := m-d-r
    let s := P.coreSize
    let D := d.choose 2
    W.decomposableBracketExponent q ≤ (r-q)*D+r^2+2*d*q+H*(D-r)+
      Nat.card P.sites.Mixed*H+s*(H^2/2) := by
  intro r H s D
  have hsp := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  have hH : P.tailHeight ≤ H := by dsimp only [H,r]; omega
  have hp : P.higherPairs ≤ H^2/2 := (simsHigherHeightPairs_le_half P.height c).trans
    (Nat.div_le_div_right (Nat.pow_le_pow_left hH 2))
  apply (W.decomposableBracketExponent_le_tailPairs q).trans
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hH) _)
    (Nat.mul_le_mul_left _ hH)) (Nat.mul_le_mul_left _ hp)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.decomposableBracketExponent_le_tailPairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.decomposableBracketExponent_le_tailPairs
