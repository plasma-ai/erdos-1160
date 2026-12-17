module

public import Erdos1160.ClassTwoKernelRankCount
public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.DihedralJointRotationFiber
public import Erdos1160.ElementaryFrattiniAction
public import Erdos1160.FixedFreeDihedralInvolutions
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.Order256RankSixFixedFreeFrattini
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount

/-!
# Rank-six fixed-point-free dihedral kernels at order 1536

The kernel is counted by the central elementary square bound. Its
rotation fixes only the identity, so a counted reflection is an actual
involution, with at most eight lifts of each binary inverter.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private def RankSixCentralElementaryFrattini (N : FiniteGrp.{0}) : Prop :=
  Group.rank N = 6 ∧ frattini N ≤ center N ∧ ∀ x ∈ frattini N, x ^ 2 = 1

private theorem gWith_central_elementary_frattini_rank_six_le :
    gWith RankSixCentralElementaryFrattini 256 ≤ 17243084 := by
  have hcount := Higman.central_elementary_square_count_rank_le 6 2
  have h : gWith RankSixCentralElementaryFrattini 256 ≤
      gWith (fun N => Higman.HasCentralElementarySquares N ∧ Group.rank N = 6) 256 := by
    apply Higman.gWith_le_of_order_cover
    intro N hN hR
    have hp := IsPGroup.of_card (p := 2) (n := 8) hN
    have hle : closure (Set.range fun x : N => x ^ 2) ≤ frattini N := by
      apply (closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      rw [← exponentTwoLayer_top_eq_frattini hp]
      exact square_mem_exponentTwoLayer (mem_top x)
    exact ⟨⟨hle.trans hR.2.1, fun x => Subtype.ext (hR.2.2 _ (hle x.property))⟩, hR.1⟩
  exact h.trans (hcount.trans_eq (by decide +kernel))

private theorem gWith_fixed_free_rank_six_dihedral_core_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hR : RankSixCentralElementaryFrattini N) :
    gWith (HasExactFixedDihedralRotation N 1) 1536 ≤ 40 * (1395 * 8) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  let P : Sylow 3 (frattiniQuotientMulAut N).range := default
  have hP : (Nat.card P - 1) / 2 ≤ 40 := by
    have hd := card_sylow_three_frattini_image_dvd_three_pow_frattini hp P
    rw [hR.1] at hd
    have hnum : (3 : ℕ) ^ ((6 : ℕ) / 2 + ((6 : ℕ) / 2).factorial.factorization 3) =
        81 := by decide +kernel
    rw [hnum] at hd
    have hPcard : Nat.card P ≤ 81 := Nat.le_of_dvd (by decide) hd
    omega
  suffices h : gWith (HasExactFixedDihedralRotation N 1) (Nat.card N * 6) ≤ 40 * (1395 * 8) by
    rwa [hN] at h
  apply gWith_exactFixed_dihedral_rotation_le_of_fiber_bound N (n := 8) (F := 1)
    (show Nat.card N = 2 ^ 8 from hN) (by decide) P hP
  intro a ha hc
  let F := {x : N // a x = x}
  let : Fintype F := Fintype.ofFinite F
  have hf (x : N) (hx : a x = x) : x = 1 := by
    let : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) ⟨1, map_one a⟩)
  have hΦ := card_frattini_order256_rank_six hN hR.1
  have hagree (g h : MulAut N) (he : frattiniQuotientMulAut N g = frattiniQuotientMulAut N h)
      (x : N) (hx : x ∈ frattini N) : g x = h x := by
    have hi : frattiniQuotientMulAut N (h⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, he, inv_mul_cancel]
    have hfix := mulAut_apply_eq_self_of_central_elementary_frattini hp hR.2.1 hR.2.2
      (h⁻¹ * g) hi x hx
    exact h.symm_apply_eq.mp hfix
  have hi := card_fixed_free_dihedral_involutions_rank_six_le hp a ha hf hR.1 hΦ hR.2.2 hagree
  have hcount := gWith_dihedralLifts_fixed_rotation_le_of_joint_predicate_sum_le N a
    (fun _ b => b * a = a⁻¹ * b) (by
      intro E S d hd
      have he := congrArg S.conjAct d.conjugation
      rw [map_mul, map_mul, map_inv, map_inv, hd] at he
      exact mul_inv_eq_iff_eq_mul.mp he)
  calc
    _ ≤ ∑ x : F, Nat.card {b : MulAut N // b ^ 2 = MulAut.conj x.val ∧ b * a = a⁻¹ * b} :=
      hcount
    _ ≤ ∑ _ : F, 1395 * 8 := Finset.sum_le_sum (fun x _ => by
      have hx : x.val = 1 := hf x x.property
      rw [hx, map_one]
      exact hi)
    _ = _ := by
      have hF : Nat.card F = 1 := hc
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card, hF]
      rfl

/-- The rank-six fixed-point-free dihedral branch contributes fewer than
eight trillion groups of order 1536. -/
theorem gWith_order1536_rank_six_fixed_free_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      Group.rank N = 6 ∧ HasExactFixedDihedralRotation N 1 E) 1536 ≤ 7697312697600 := by
  have hcover : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 6 ∧
      HasExactFixedDihedralRotation N 1 E) 1536 ≤
      gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ RankSixCentralElementaryFrattini N ∧
        HasExactFixedDihedralRotation N 1 E) 1536 := by
    apply Higman.gWith_le_of_order_cover
    rintro E _ ⟨N, hN, hr, S, d, hc⟩
    let a := S.conjAct d.rotation
    have ha3 : a ^ 3 = 1 := by change S.conjAct d.rotation ^ 3 = 1; rw [← map_pow, d.rotation_cube, map_one]
    have hf (x : N) (hx : a x = x) : x = 1 := by
      let F := {y : N // a y = y}
      let : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp hc.le
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) ⟨1, map_one a⟩)
    obtain ⟨hcent, ⟨u⟩⟩ := order256_rank_six_fixed_free_frattini hN hr a ha3 hf
    refine ⟨N, hN, ⟨hr, hcent, fun x hx => ?_⟩, S, d, hc⟩
    have hsq (y : Multiplicative (ZMod 2 × ZMod 2)) : y ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      change 2 • y.toAdd = 0
      rw [two_nsmul]
      exact CharTwo.add_self_eq_zero _
    have he : (⟨x, hx⟩ : frattini N) ^ 2 = 1 :=
      u.injective (by rw [map_pow, map_one, hsq])
    exact congrArg Subtype.val he
  have hcount := gWith_by_restricted_kernel_le RankSixCentralElementaryFrattini
    (fun N => HasExactFixedDihedralRotation N 1) 256 1536 (40 * (1395 * 8))
    (fun _ _ _ u => hasExactFixedDihedralRotation_changeKernel _ _ _ u)
    gWith_fixed_free_rank_six_dihedral_core_le
  exact hcover.trans (hcount.trans (Nat.mul_le_mul_right _ gWith_central_elementary_frattini_rank_six_le))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_rank_six_fixed_free_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_rank_six_fixed_free_dihedral_le
