module

public import Erdos1160.NormalTwoFixedFrattiniProfileCount
public import Erdos1160.DihedralLargeMovingBudget

import Erdos1160.BinaryTernaryMovingUniform
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The large-moving-rank count for fixed-Frattini normal Sylow two groups -/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- The rotation fixes the binary kernel's Frattini subgroup pointwise
and its displacement group has generator rank at least `2 * k`. -/
def HasNormalTwoFixedFrattiniMovingRank (n k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ P : FiniteGrp.{0}, Nat.card P = 2 ^ n ∧
    ∃ ψ : Multiplicative (ZMod 3) →* MulAut P,
      Nonempty (G ≃* P ⋊[ψ] Multiplicative (ZMod 3)) ∧
      let α := ψ (Multiplicative.ofAdd 1)
      (∀ y ∈ frattini P, α y = y) ∧ 2 * k ≤ Group.rank (displacementSubgroup α)

/-- The rotation moves at least one third of the binary kernel's exponent. -/
abbrev HasNormalTwoFixedFrattiniLargeMovingRank (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalTwoFixedFrattiniMovingRank n ((n + 5) / 6) G

/-- The moving rank is even, and the intrinsic Frattini group embeds in
the fixed group. These two facts give the profile ranges. -/
theorem exists_normal_two_fixed_frattini_moving_profile {n k : ℕ} {G : FiniteGrp.{0}}
    (hG : HasNormalTwoFixedFrattiniMovingRank n k G) :
    ∃ x ∈ Icc k (n / 2), ∃ w ∈ range (n - 2 * x + 1),
      HasNormalTwoFixedFrattiniProfile (n - 2 * x) x w G := by
  obtain ⟨P, hP, ψ, eG, hfix, hlarge⟩ := hG
  let α := ψ (Multiplicative.ofAdd 1)
  let D := displacementSubgroup α
  have hp : IsPGroup 2 P := IsPGroup.of_card hP
  have hα3 : α ^ 3 = 1 := by
    dsimp only [α]
    rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let V := Fin (Group.rank P) → ZMod 2
  let A := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut P α))
  have hA3 : A ^ 3 = 1 := by
    dsimp only [A]
    rw [← map_pow, ← map_pow, ← map_pow, hα3, map_one, map_one, map_one]
  obtain ⟨x, hx⟩ := binary_fixed_free_finrank_even (ternaryMovingRotation A hA3)
    (ternaryMovingRotation_cube A hA3) (ternaryMovingRotation_free A hA3)
  have hx' : Module.finrank (ZMod 2) (ternaryMoving A) = 2 * x := by omega
  have hrank := (displacementSubgroup_rank_card hp α hα3 hfix e).1
  change Group.rank D = Module.finrank (ZMod 2) (ternaryMoving A) at hrank
  have hr : Group.rank D = 2 * x := hrank.trans hx'
  have hcard := card_fixed_mul_two_pow_displacement_rank hp α hα3 hfix
  change Nat.card (α.toMonoidHom.eqLocus (MonoidHom.id P)) * 2 ^ Group.rank D = Nat.card P at hcard
  rw [hr, hP] at hcard
  have hxle : 2 * x ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ Nat.card_pos).trans_eq hcard)
  have hsplit : n - 2 * x + 2 * x = n := by omega
  have hfixed : Nat.card (α.toMonoidHom.eqLocus (MonoidHom.id P)) = 2 ^ (n - 2 * x) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (2 * x))
    rw [← pow_add, hsplit, hcard]
  obtain ⟨w, hw⟩ := ((hp.to_subgroup D).to_subgroup (frattini D)).exists_card_eq
  have hwle : w ≤ n - 2 * x := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
    have h := card_displacement_frattini_le_fixed hp α hα3 hfix
    change Nat.card (frattini D) ≤ Nat.card (α.toMonoidHom.eqLocus (MonoidHom.id P)) at h
    rwa [hw, hfixed] at h)
  have hxmem : x ∈ Icc k (n / 2) := by
    change 2 * k ≤ Group.rank D at hlarge
    rw [hr] at hlarge
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  exact ⟨x, hxmem, w, mem_range.mpr (by omega), P, hP.trans (congrArg (2 ^ ·) hsplit.symm),
    ψ, eG, hfix, hr, hw⟩

/-- The sum of the covering profile counts bounds the actual group classes. -/
theorem gWith_normal_two_fixed_frattini_moving_le_profile_sum (n k : ℕ) :
    gWith (HasNormalTwoFixedFrattiniMovingRank n k) (3 * 2 ^ n) ≤
      ∑ x ∈ Icc k (n / 2), ∑ w ∈ range (n - 2 * x + 1),
        g (2 ^ (n - 2 * x)) * 2 ^ (w * x * x) * 2 ^ (w * (n - 2 * x)) := by
  classical
  let X := Icc k (n / 2)
  let W (x : X) := range (n - 2 * x.val + 1)
  let I := Σ x : X, W x
  let P (i : I) := HasNormalTwoFixedFrattiniProfile (n - 2 * i.1.val) i.1.val i.2.val
  let F (x w : ℕ) := g (2 ^ (n - 2 * x)) * 2 ^ (w * x * x) * 2 ^ (w * (n - 2 * x))
  have hcover : gWith (HasNormalTwoFixedFrattiniMovingRank n k) (3 * 2 ^ n) ≤
      ∑ i : I, gWith (P i) (3 * 2 ^ n) := by
    apply Higman.gWith_le_sum_of_order_cover P
    intro G _ hG
    obtain ⟨x, hx, w, hw, hprofile⟩ := exists_normal_two_fixed_frattini_moving_profile hG
    exact ⟨⟨⟨x, hx⟩, ⟨w, hw⟩⟩, hprofile⟩
  have hbound (i : I) : gWith (P i) (3 * 2 ^ n) ≤ F i.1.val i.2.val := by
    have hx := (mem_Icc.mp i.1.property).2
    have he : n - 2 * i.1.val + 2 * i.1.val = n := by omega
    have h := gWith_normal_two_fixed_frattini_profile_le (n - 2 * i.1.val) i.1.val i.2.val
    rwa [he] at h
  calc
    _ ≤ ∑ i : I, gWith (P i) (3 * 2 ^ n) := hcover
    _ ≤ ∑ i : I, F i.1.val i.2.val := sum_le_sum fun i _ => hbound i
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [W, Finset.sum_coe_sort]
      exact Finset.sum_coe_sort X (fun x => ∑ w ∈ range (n - 2 * x + 1), F x w)

private theorem gWith_normal_two_fixed_frattini_moving_le_moving_profile_sum (r n : ℕ) :
    gWith (HasNormalTwoFixedFrattiniMovingRank n ((n + r) / (r + 1))) (3 * 2 ^ n) ≤
      normalTwoMovingProfileSum r n := by
  simpa only [normalTwoMovingProfileSum, normalTwoLargeMovingProfileWeight,
    pow_two, Nat.mul_assoc] using
      gWith_normal_two_fixed_frattini_moving_le_profile_sum n ((n + r) / (r + 1))

/-- From binary kernel exponent 76, the large-moving family uses at most one
part in 128 of the groups outside the normal cyclic order-four replacement
at its first dyadic endpoint. -/
theorem mul_gWith_normal_two_fixed_frattini_large_moving_le {n : ℕ} (hn : 76 ≤ n) :
    128 * gWith (HasNormalTwoFixedFrattiniLargeMovingRank n) (3 * 2 ^ n) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 2)) := by
  exact (Nat.mul_le_mul_left 128
    (gWith_normal_two_fixed_frattini_moving_le_moving_profile_sum 5 n)).trans
    (normal_two_large_moving_profile_budget hn)

/-- From binary kernel exponent 315, moving at least one fifth of the
binary exponent suffices for the same fraction at the first dyadic endpoint. -/
theorem mul_gWith_normal_two_fixed_frattini_fifth_moving_le {n : ℕ} (hn : 315 ≤ n) :
    128 * gWith (HasNormalTwoFixedFrattiniMovingRank n ((n + 9) / 10)) (3 * 2 ^ n) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 2)) :=
  (Nat.mul_le_mul_left 128
    (gWith_normal_two_fixed_frattini_moving_le_moving_profile_sum 9 n)).trans
    (normal_two_moving_profile_budget_tenth hn)

end Erdos1160

/-- info: 'Erdos1160.gWith_normal_two_fixed_frattini_moving_le_profile_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_two_fixed_frattini_moving_le_profile_sum

/-- info: 'Erdos1160.mul_gWith_normal_two_fixed_frattini_large_moving_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_gWith_normal_two_fixed_frattini_large_moving_le

/-- info: 'Erdos1160.mul_gWith_normal_two_fixed_frattini_fifth_moving_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_gWith_normal_two_fixed_frattini_fifth_moving_le
