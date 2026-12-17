module

public import Erdos1160.DihedralFixedFrattiniProfileCount
public import Erdos1160.DihedralLargeMovingBudget

import Erdos1160.BinaryTernaryMovingUniform
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.TernaryDisplacementFixedIndex
import Erdos1160.TernaryDisplacementMoving

/-! # The large-moving-rank count for fixed-Frattini dihedral extensions -/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

/-- The binary kernel admits a rotation fixing its Frattini subgroup pointwise
with displacement rank at least one `l`th of its binary exponent. -/
def HasDihedralFixedFrattiniMovingRank (l n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧
    ∃ S : GroupExtension N G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      (∀ y ∈ frattini N, S.conjAct d.rotation y = y) ∧
      n ≤ l * Group.rank (displacementSubgroup (S.conjAct d.rotation))

/-- The fixed-Frattini extensions with displacement rank at least one third
of the binary core exponent. -/
def HasDihedralFixedFrattiniLargeMovingRank (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasDihedralFixedFrattiniMovingRank 3 n G

/-- Every extension in the large-moving-rank family occurs in the bounded
profile ranges of the numerical estimate. -/
theorem exists_dihedral_fixed_frattini_moving_profile {l n : ℕ} {G : FiniteGrp.{0}} (hl : 0 < l)
    (hG : HasDihedralFixedFrattiniMovingRank l n G) :
    ∃ x ∈ Icc ((n + (2 * l - 1)) / (2 * l - 1 + 1)) (n / 2), ∃ w ∈ range (n - 2 * x + 1),
      HasDihedralFixedFrattiniProfile (n - 2 * x) x w G := by
  obtain ⟨N, hN, S, d, hfix, hlarge⟩ := hG
  let a := S.conjAct d.rotation
  let D := displacementSubgroup a
  have hpg : IsPGroup 2 N := IsPGroup.of_card hN
  have ha3 : a ^ 3 = 1 := by
    change S.conjAct d.rotation ^ 3 = 1
    rw [← map_pow, d.rotation_cube, map_one]
  obtain ⟨e⟩ := frattini_binary_coordinates hpg
  let V := Fin (Group.rank N) → ZMod 2
  let A := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut N a))
  have hA3 : A ^ 3 = 1 := by
    dsimp only [A]
    rw [← map_pow, ← map_pow, ← map_pow, ha3, map_one, map_one, map_one]
  obtain ⟨x, hx⟩ := binary_fixed_free_finrank_even (ternaryMovingRotation A hA3)
    (ternaryMovingRotation_cube A hA3) (ternaryMovingRotation_free A hA3)
  have hx' : Module.finrank (ZMod 2) (ternaryMoving A) = 2 * x := by omega
  have hrank := (displacementSubgroup_rank_card hpg a ha3 hfix e).1
  change Group.rank D = Module.finrank (ZMod 2) (ternaryMoving A) at hrank
  have hr : Group.rank D = 2 * x := hrank.trans hx'
  have hcard := card_fixed_mul_two_pow_displacement_rank hpg a ha3 hfix
  change Nat.card (a.toMonoidHom.eqLocus (MonoidHom.id N)) * 2 ^ Group.rank D = Nat.card N at hcard
  rw [hr, hN] at hcard
  have hxle : 2 * x ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ Nat.card_pos).trans_eq hcard)
  have hsplit : n - 2 * x + 2 * x = n := by omega
  have hfixed : Nat.card (a.toMonoidHom.eqLocus (MonoidHom.id N)) = 2 ^ (n - 2 * x) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (2 * x))
    rw [← pow_add, hsplit, hcard]
  obtain ⟨w, hw⟩ := ((hpg.to_subgroup D).to_subgroup (frattini D)).exists_card_eq
  have hwle : w ≤ n - 2 * x := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
    have h := card_displacement_frattini_le_fixed hpg a ha3 hfix
    change Nat.card (frattini D) ≤ Nat.card (a.toMonoidHom.eqLocus (MonoidHom.id N)) at h
    rwa [hw, hfixed] at h)
  have hxmem : x ∈ Icc ((n + (2 * l - 1)) / (2 * l - 1 + 1)) (n / 2) := by
    change n ≤ l * Group.rank D at hlarge
    rw [hr, ← Nat.mul_assoc, Nat.mul_comm l 2] at hlarge
    refine mem_Icc.mpr ⟨?_, by omega⟩
    apply (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr
    rw [show 2 * l - 1 + 1 = 2 * l by omega]
    exact Nat.add_le_add_right hlarge _
  exact ⟨x, hxmem, w, mem_range.mpr (by omega), N, hN.trans (congrArg (2 ^ ·) hsplit.symm),
    S, d, hfix, hr, hw⟩

/-- Every extension with displacement rank at least one third of its binary
core exponent occurs in the corresponding bounded profile ranges. -/
theorem exists_dihedral_fixed_frattini_large_moving_profile {n : ℕ} {G : FiniteGrp.{0}}
    (hG : HasDihedralFixedFrattiniLargeMovingRank n G) :
    ∃ x ∈ Icc ((n + 5) / 6) (n / 2), ∃ w ∈ range (n - 2 * x + 1),
      HasDihedralFixedFrattiniProfile (n - 2 * x) x w G :=
  exists_dihedral_fixed_frattini_moving_profile (by decide) hG

/-- Summing the counts for the covering profiles bounds the entire family. -/
theorem gWith_dihedral_fixed_frattini_moving_le_profile_sum {l : ℕ} (hl : 0 < l) (n : ℕ) :
    gWith (HasDihedralFixedFrattiniMovingRank l n) (2 ^ n * 6) ≤
      dihedralMovingProfileSum (2 * l - 1) n := by
  classical
  let X := Icc ((n + (2 * l - 1)) / (2 * l - 1 + 1)) (n / 2)
  let W (x : X) := range (n - 2 * x.val + 1)
  let I := Σ x : X, W x
  let P (i : I) := HasDihedralFixedFrattiniProfile (n - 2 * i.1.val) i.1.val i.2.val
  have hcover : gWith (HasDihedralFixedFrattiniMovingRank l n) (2 ^ n * 6) ≤
      ∑ i : I, gWith (P i) (2 ^ n * 6) := by
    apply Higman.gWith_le_sum_of_order_cover P
    intro G _ hG
    obtain ⟨x, hx, w, hw, hprofile⟩ := exists_dihedral_fixed_frattini_moving_profile hl hG
    exact ⟨⟨⟨x, hx⟩, ⟨w, hw⟩⟩, hprofile⟩
  have hbound (i : I) :
      gWith (P i) (2 ^ n * 6) ≤ dihedralLargeMovingProfileWeight
        (n - 2 * i.1.val) i.1.val i.2.val := by
    have hx := (mem_Icc.mp i.1.property).2
    have he : n - 2 * i.1.val + 2 * i.1.val = n := by omega
    have h := gWith_dihedral_fixed_frattini_profile_le (n - 2 * i.1.val) i.1.val i.2.val
    rw [he] at h
    simpa only [P, dihedralLargeMovingProfileWeight, pow_two, Nat.mul_assoc] using h
  calc
    _ ≤ ∑ i : I, gWith (P i) (2 ^ n * 6) := hcover
    _ ≤ ∑ i : I, dihedralLargeMovingProfileWeight (n - 2 * i.1.val) i.1.val i.2.val :=
      sum_le_sum fun i _ => hbound i
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [W, Finset.sum_coe_sort]
      exact Finset.sum_coe_sort X (fun x =>
        ∑ w ∈ range (n - 2 * x + 1), dihedralLargeMovingProfileWeight (n - 2 * x) x w)

/-- Bound the family of extensions with displacement rank at least one third
of the core exponent by its profile sum. -/
theorem gWith_dihedral_fixed_frattini_large_moving_le_profile_sum (n : ℕ) :
    gWith (HasDihedralFixedFrattiniLargeMovingRank n) (2 ^ n * 6) ≤
      dihedralLargeMovingProfileSum n :=
  gWith_dihedral_fixed_frattini_moving_le_profile_sum (by decide : 0 < 3) n

/-- From core exponent 82, one part in 128 of the binary groups outside the
normal cyclic order-four replacement pays for the whole large-moving family. -/
theorem mul_gWith_dihedral_fixed_frattini_large_moving_le {n : ℕ} (hn : 82 ≤ n) :
    128 * gWith (HasDihedralFixedFrattiniLargeMovingRank n) (2 ^ n * 6) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 3)) :=
  (Nat.mul_le_mul_left 128 (gWith_dihedral_fixed_frattini_large_moving_le_profile_sum n)).trans
    (dihedral_large_moving_profile_budget hn)

/-- From core exponent 330, one part in 128 of the restricted binary groups
pays for the fixed-Frattini family with displacement rank at least one fifth
of the core exponent. -/
theorem mul_gWith_dihedral_fixed_frattini_moving_fifth_le {n : ℕ} (hn : 330 ≤ n) :
    128 * gWith (HasDihedralFixedFrattiniMovingRank 5 n) (2 ^ n * 6) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 3)) :=
  (Nat.mul_le_mul_left 128 (gWith_dihedral_fixed_frattini_moving_le_profile_sum (by decide) n)).trans
    (dihedral_moving_profile_budget_tenth hn)

end Erdos1160

/-- info: 'Erdos1160.exists_dihedral_fixed_frattini_large_moving_profile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_dihedral_fixed_frattini_large_moving_profile

/-- info: 'Erdos1160.mul_gWith_dihedral_fixed_frattini_large_moving_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_gWith_dihedral_fixed_frattini_large_moving_le

/-- info: 'Erdos1160.mul_gWith_dihedral_fixed_frattini_moving_fifth_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_gWith_dihedral_fixed_frattini_moving_fifth_le
