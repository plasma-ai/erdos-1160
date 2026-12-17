module

public import Erdos1160.HigmanSimsOrderedMixedSites
public import Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsCommonFirstDepth

/-!
# Retain the actual number of mixed sites in the full profile cost
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

include W in
/-- All weight-two rows use selected mixed sites. The power rows retain the
second rank, and the higher rows retain the strict pair sum. -/
theorem totalExponent_add_breadth_le_orderedSites (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let z := m-d
    let r := P.layout.layerSize 2
    let s := P.coreSize
    let H := z-r
    P.totalExponent + (d-s).choose 2 * P.totalBreadth ≤
      z*(d.choose 2-r) + d*z + (r+Nat.card P.sites.Mixed)*H + (s+1)*P.higherPairs := by
  classical
  intro z r s H
  let A := d.choose 2-r
  let Q := (d-s).choose 2
  let I := Finset.Ico 2 c
  let F := Nat.card P.sites.Mixed
  let a := fun i : ℕ => if i=2 then F else s*P.layout.layerSize i
  let g := fun i : ℕ => if i=2 then a 2*P.height 3 else min (P.layout.layerSize i*(s*P.height (i+1)))
    (s*(P.breadth i*(P.height i+P.height (i+1)-P.breadth i+1)))
  let R := ∑ i ∈ I, (a i*(∑ j ∈ Finset.Icc (i+2) c, P.height j) + g i)
  have hrz : r ≤ z := secondRank_le_orderComplement hc h₁ h₂
  have hzr : r+H=z := by dsimp only [H]; omega
  have h₂' : P.height 2=r := height_eq_size h₂
  have hH : (∑ i ∈ Finset.Icc 3 c, P.height i) = H := P.sum_height_ge_three h₁ h₂
  have htotal : (∑ i ∈ Finset.Icc 2 c, P.height i) = z := by
    rw [split_heights (by omega : 2 ≤ c), h₂', show 2+1=3 by decide, hH, hzr]
  have hsum : (∑ i ∈ I, P.height i) ≤ z := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le⟩)
  have hB : P.totalBreadth ≤ z := by
    apply le_trans _ hsum
    apply Finset.sum_le_sum
    intro i hi
    have hp : 0 < i := by have := (Finset.mem_Ico.mp hi).1; omega
    have h := (P.sites.breadth_spec W.chart.actual hp).1
    rw [W.breadth _ hp, W.radix] at h
    exact h
  have hQ : Q ≤ A := by
    have he := Nat.card_le_card_of_injective P.sites.secondSite P.sites.secondSite.injective
    simp only [Nat.card_fin, card_simsFirstPairWithCoreEndpoint, P.2.1.property] at he
    have hb := Nat.choose_le_choose 2 (Nat.sub_le d s)
    change Q ≤ d.choose 2-r
    change r ≤ d.choose 2-Q at he
    dsimp only [Q] at *
    omega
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
    _ = F*H+s*P.higherPairs := by
      rw [split_heights (i := 2) (by omega),show a 2 = F by simp [a],
        ← Finset.Icc_add_one_left_eq_Ioc,show (∑ j ∈ Finset.Icc (2+1) c, P.height j) = H from hH]
      congr 1
      unfold SimsOuterProfile.higherPairs
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi₃ : 3 ≤ i := (Finset.mem_Icc.mp hi).1
      have hb := height_eq_size (W.binary_all h₁ h₂ i (by omega))
      simp only [a,ite_eq_right (by omega : i ≠ 2),hb,Nat.mul_assoc]
  have hbr : P.sites.sharpRadixExponent P.radixExponent P.breadth c = A*z+R-Q*P.totalBreadth := by
    unfold SimsCurrentSites.sharpRadixExponent
    dsimp only
    rw [P.2.1.property, ← P.sites.card_mixed]
    change A*P.height 2 + A*(∑ i ∈ Finset.Icc 3 c, P.height i)+R-Q*P.totalBreadth = _
    rw [h₂',hH,← Nat.mul_add,hzr]
  have hbr' : P.sites.sharpRadixExponent P.radixExponent P.breadth c + Q*P.totalBreadth = A*z+R := by
    rw [hbr, Nat.sub_add_cancel ((Nat.mul_le_mul hQ hB).trans (Nat.le_add_right _ _))]
  have hpower : simsPowerArrayExponent P.layout P.radixExponent c = d*z+r*H+P.higherPairs :=
    W.commonFirst_power_eq hc h₁ h₂
  change simsPowerArrayExponent P.layout P.radixExponent c + _ + Q*P.totalBreadth ≤
    z*A+d*z+(r+F)*H+(s+1)*P.higherPairs
  rw [Nat.add_assoc, hbr',hpower,Nat.add_mul r,Nat.add_mul s,one_mul,Nat.mul_comm z A]
  omega

end SimsOuterProfile.Witness

end Erdos1160.Higman
