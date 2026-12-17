module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.MixedOddThreeCoreRank
public import Erdos1160.RestrictedKernelCount

@[expose] public section

open GroupExtension

namespace Erdos1160

private theorem gWith_mixed_dihedral_fixed_rank_kernel_le (N : FiniteGrp.{0}) {n r : ℕ}
    (hN : Nat.card N = 2 ^ n) (hr : Group.rank N = r) :
    gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) ≤
      ((3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2) *
        (2 ^ (n * r) * 2 ^ (n - 2)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hP : Nat.card P ≤ 3 ^ (r / 2 + (r / 2).factorial.factorization 3) := by
    apply Nat.le_of_dvd (by positivity)
    simpa only [hr] using
      card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN) P
  have hC (σ : MulAut N) (_ : orderOf σ = 3) :
      Nat.card (Subgroup.centralizer ({σ} : Set (MulAut N))) ≤ 2 ^ (n * r) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (by
      simpa only [hN, hr, ← pow_mul] using card_mulAut_le_card_pow_rank N)
  have hB : (Nat.card P - 1) / 2 ≤
      (3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2 := by omega
  have h := gWith_nontrivial_dihedral_rotation_le N hN P hC
  rw [hN] at h
  exact h.trans (Nat.mul_le_mul_right _ hB)

/-- Count mixed-Sylow classes over the rank-`r` core classes, using the
three-primary part at rank `r` and the fixed-point bound on each kernel. -/
theorem mixed_odd_three_core_rank_classes_le_sharp (n r : ℕ) :
    gWith (HasMixedOddThreeCoreRank n r) (2 ^ n * 6) ≤
      gWith (fun N => Group.rank N = r) (2 ^ n) *
        (((3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2) *
          (2 ^ (n * r) * 2 ^ (n - 2))) := by
  let Q (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0},
    Nat.card N = 2 ^ n ∧ Group.rank N = r ∧ HasNontrivialDihedralRotation N G
  have hcover : gWith (HasMixedOddThreeCoreRank n r) (2 ^ n * 6) ≤ gWith Q (2 ^ n * 6) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, h⟩
    exact ⟨hG, has_nontrivial_dihedral_rotation_of_hasMixedOddThreeCoreRank hG h⟩
  apply hcover.trans
  apply gWith_by_restricted_kernel_le (fun N => Group.rank N = r)
    (fun N E => HasNontrivialDihedralRotation N E)
  · rintro N N' E e ⟨S, d, hd⟩
    refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
    change (changeKernel e S).conjAct d.rotation ≠ 1
    rw [changeKernel_conjAct]
    exact fun h => hd ((MulAut.congr e.symm).injective (h.trans (map_one _).symm))
  · intro N hN hr
    exact gWith_mixed_dihedral_fixed_rank_kernel_le N hN hr

/-- A single binary exponent bounds the mixed-Sylow contribution per
rank-`r` core class of order `2^n`. -/
theorem mixed_odd_three_core_rank_classes_le (n r : ℕ) :
    gWith (HasMixedOddThreeCoreRank n r) (2 ^ n * 6) ≤
      gWith (fun N => Group.rank N = r) (2 ^ n) * 2 ^ (n * r + 2 * r + n) := by
  apply (mixed_odd_three_core_rank_classes_le_sharp n r).trans
  apply Nat.mul_le_mul_left
  have hval : r / 2 + (r / 2).factorial.factorization 3 ≤ r := by
    rw [← Higman.factorization_glCard_three]
    exact Higman.factorization_glCard_three_le r
  have hrotation : (3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2 ≤
      2 ^ (2 * r) := by
    rw [pow_mul]
    have hbase := Nat.pow_le_pow_right (by decide : 0 < 3) hval
    exact (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans
      (hbase.trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) r)))
  calc
    _ ≤ 2 ^ (2 * r) * (2 ^ (n * r) * 2 ^ n) :=
      Nat.mul_le_mul hrotation (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega

end Erdos1160

/-- info: 'Erdos1160.mixed_odd_three_core_rank_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_odd_three_core_rank_classes_le
