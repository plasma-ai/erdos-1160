module

public import Erdos1160.HigmanSimsCoreAdjointTail
import all Erdos1160.HigmanSimsRawBreadthDepth

/-!
# Remove empty final layers from a realized outer profile
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type}
  [Group G] [Finite G] (W : P.Witness G)

/-- Use the same composition, sites and chart at any valid upper bound on
the mark weights. Only the length of the stored breadth code changes. -/
noncomputable def atCutoff {b : ℕ} (hw : ∀ p, P.layout.weight p ≤ b) : SimsOuterProfile m d b := by
  let L : SimsRankLayout P.size d b := ⟨⟨P.layout, hw⟩, P.2.1.property⟩
  refine ⟨P.1, L, P.2.2.1, P.sites, fun i => ⟨P.sites.breadth W.chart.actual i.val, ?_⟩⟩
  have h := P.sites.breadth_le_min W.chart.actual (Finset.mem_Icc.mp i.property).1
  rw [W.radix] at h
  exact Nat.lt_succ_of_le h

/-- The existing stored presentation witnesses the profile at the new cutoff. -/
noncomputable def witnessAtCutoff {b : ℕ} (hw : ∀ p, P.layout.weight p ≤ b) : (W.atCutoff hw).Witness G where
  chart := W.chart
  radix := W.radix
  breadth i hi := by
    have he : (W.atCutoff hw).breadth i = (P.sites.breadthCode W.chart.actual b).decode i := by
      by_cases hm : i ∈ Finset.Icc 1 b <;>
        simp [SimsOuterProfile.breadth, atCutoff, SimsBreadthAlphabet.decode, SimsCurrentSites.breadthCode, hm]
    exact (P.sites.decode_breadthCode W.chart.actual hw hi).symm.trans he.symm
  boundedPower := W.boundedPower
  boundedBracket := W.boundedBracket
  second := W.second
  third := W.third
  even := W.even

variable [Group.IsNilpotent G]

include W in
/-- Each predecessor of an occupied layer is occupied. -/
private theorem height_pos_of_higher {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j)
    (hc : j ≤ c) (hj : 0 < P.height j) : 0 < P.height i := by
  induction j, hij using Nat.le_induction with
  | base => exact hj
  | succ j hij ih =>
    have hs := W.successor_le_breadth (i := j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hb := (P.sites.breadth_spec W.chart.actual (show 0 < j by omega)).1
    rw [W.breadth j (by omega), W.radix] at hb
    change P.breadth j ≤ P.height j at hb
    apply ih (by omega)
    by_contra! h
    have hzero : P.breadth j = 0 := by omega
    rw [hzero, mul_zero] at hs
    omega

include W in
/-- An occupied weight j needs all j minus two higher successors. -/
theorem sub_two_le_occupiedSuccessors {j : ℕ} (hc : j ≤ c) (hj : 0 < P.height j) :
    j-2 ≤ P.occupiedSuccessors := by
  let f (i : ℕ) : ℕ := if 0 < P.height (i+1) then 1 else 0
  have hone (i : ℕ) (hi : i ∈ Finset.Ico 2 j) : f i = 1 := by
    have h := Finset.mem_Ico.mp hi
    exact ite_eq_left (W.height_pos_of_higher (by omega) (by omega : i+1 ≤ j) hc hj)
  calc
    _ = ∑ i ∈ Finset.Ico 2 j, f i := by rw [Finset.sum_congr rfl hone]; simp
    _ ≤ _ := Finset.sum_le_sum_of_subset fun i hi =>
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.trans_le hc⟩

include W in
/-- Total breadth bounds the weight of every stored mark, independently
of the cutoff used to enumerate the chart. -/
theorem weight_le_two_add_totalBreadth (p : Fin P.size) : P.layout.weight p ≤ 2+P.totalBreadth := by
  let j := P.layout.weight p
  obtain ⟨q, _⟩ := P.layout.locate_of_weight (show P.layout.weight p = j from rfl)
  have hp : 0 < P.height j := lt_of_lt_of_le (P.1.one_le_blocksFun (P.layout.locate j q))
    (Finset.single_le_sum (f := P.radixExponent j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q))
  have hjc : j ≤ c := P.2.1.val.property p
  have h := (W.sub_two_le_occupiedSuccessors hjc hp).trans W.occupiedSuccessors_le_totalBreadth
  change j ≤ _
  omega

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.weight_le_two_add_totalBreadth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.weight_le_two_add_totalBreadth
