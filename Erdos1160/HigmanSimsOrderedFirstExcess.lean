module

public import Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsRawBreadthDepth

/-!
# Ordered mixed positions and the first-layer excess
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G]
  [Group.IsNilpotent G] (W : P.Witness G)

omit [Group.IsNilpotent G] in
include W in
/-- Each excess bit in the first layer removes a full first-pair row. The
second-rank pivot square and all actual breadth credits are retained. -/
theorem totalExponent_add_firstExcess_le_ordered (hc : 3 ≤ c) :
    let z := m-d
    let r := P.layout.layerSize 2
    let s := P.coreSize
    let D := d.choose 2
    let Q := (d-s).choose 2
    let H := P.tailHeight
    P.totalExponent + P.firstExcess*D + r^2 + Q*P.totalBreadth ≤
      z*D + d*z + Nat.card P.sites.Mixed*H+s*P.higherPairs + H^2 := by
  classical
  intro z r s D Q H
  let A := D-r
  let I := Finset.Ico 2 c
  let F := Nat.card P.sites.Mixed
  let a := fun i : ℕ => if i=2 then F else s*P.layout.layerSize i
  let g := fun i : ℕ => if i=2 then a 2*P.height 3 else min (P.layout.layerSize i*(s*P.height (i+1)))
    (s*(P.breadth i*(P.height i+P.height (i+1)-P.breadth i+1)))
  let R := ∑ i ∈ I, (a i*(∑ j ∈ Finset.Icc (i+2) c, P.height j) + g i)
  have hsplit := first_excess_split (P := P) hc
  have htotal : (∑ i ∈ Finset.Icc 2 c, P.height i) = P.height 2+H :=
    split_heights (by omega : 2 ≤ c)
  have hB : P.totalBreadth ≤ P.height 2+H := by
    have hsub : (∑ i ∈ I, P.height i) ≤ P.height 2+H := by
      rw [← htotal]
      exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le⟩)
    apply le_trans _ hsub
    apply Finset.sum_le_sum
    intro i hi
    have hp : 0 < i := by have := (Finset.mem_Ico.mp hi).1; omega
    have h := (P.sites.breadth_spec W.chart.actual hp).1
    rw [W.breadth _ hp, W.radix] at h
    exact h
  have he := Nat.card_le_card_of_injective P.sites.secondSite P.sites.secondSite.injective
  simp only [Nat.card_fin, card_simsFirstPairWithCoreEndpoint, P.2.1.property] at he
  change r ≤ D-Q at he
  have hQD : Q ≤ D := Nat.choose_le_choose 2 (Nat.sub_le d s)
  have hQ : Q ≤ A := by dsimp only [A]; omega
  have hR : R ≤ F*H+s*P.higherPairs := calc
    _ ≤ ∑ i ∈ I, a i*(∑ j ∈ Finset.Ioc i c, P.height j) := by
      apply Finset.sum_le_sum
      intro i hi
      have hil := Finset.mem_Ico.mp hi
      have hg : g i ≤ a i*P.height (i+1) := by
        by_cases he : i=2
        · simp [g,he]
        · simpa only [g,a,ite_eq_right he,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
            (min_le_left (P.layout.layerSize i*(s*P.height (i+1)))
              (s*(P.breadth i*(P.height i+P.height (i+1)-P.breadth i+1))))
      calc
        _ ≤ a i*(∑ j ∈ Finset.Icc (i+2) c, P.height j) + a i*P.height (i+1) :=
          Nat.add_le_add_left hg _
        _ = a i*(P.height (i+1) + ∑ j ∈ Finset.Icc (i+2) c, P.height j) := by ring
        _ = _ := by rw [← split_heights (i := i+1) (by omega),Finset.Icc_add_one_left_eq_Ioc]
    _ = ∑ i ∈ Finset.Icc 2 c, a i*(∑ j ∈ Finset.Ioc i c, P.height j) := by
      dsimp only [I]
      rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_succ_top (by omega : 2 ≤ c)]
      simp
    _ ≤ F*H+s*P.higherPairs := by
      rw [split_heights (i := 2) (by omega),show a 2 = F by simp [a],
        ← Finset.Icc_add_one_left_eq_Ioc,show (∑ j ∈ Finset.Icc (2+1) c, P.height j) = H from rfl]
      apply Nat.add_le_add_left
      unfold SimsOuterProfile.higherPairs
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi₃ : 3 ≤ i := (Finset.mem_Icc.mp hi).1
      simp only [a,ite_eq_right (by omega : i ≠ 2),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (layerSize_le_height P i))
  have hbr : P.sites.sharpRadixExponent P.radixExponent P.breadth c + Q*P.totalBreadth =
      A*(P.height 2+H)+R := by
    unfold SimsCurrentSites.sharpRadixExponent
    dsimp only
    rw [P.2.1.property, ← P.sites.card_mixed]
    change A*P.height 2+A*H+R-Q*P.totalBreadth+Q*P.totalBreadth = _
    rw [← Nat.mul_add, Nat.sub_add_cancel ((Nat.mul_le_mul hQ hB).trans (Nat.le_add_right _ _))]
  have hpower : simsPowerArrayExponent P.layout P.radixExponent c ≤
      d*z + r*(H+(P.height 2-r)) + H^2 := power_arbitrary_radix_le (P := P) hc
  have hz : z=P.firstExcess+P.height 2+H := by dsimp only [z,H]; omega
  have hA : A+r=D := Nat.sub_add_cancel (he.trans (Nat.sub_le _ _))
  have hr : r ≤ P.height 2 := layerSize_le_height P 2
  have heq : A*(P.height 2+H)+P.firstExcess*D+r^2+r*(H+(P.height 2-r))=z*D := by
    have h₂ := Nat.sub_add_cancel hr
    rw [hz, ← hA]
    nlinarith only [congrArg (fun n : ℕ => r*n) h₂]
  change simsPowerArrayExponent P.layout P.radixExponent c + _ + _ + _ + Q*P.totalBreadth ≤
    z*D+d*z+F*H+s*P.higherPairs+H^2
  omega

end Erdos1160.Higman.SimsOuterProfile.Witness
