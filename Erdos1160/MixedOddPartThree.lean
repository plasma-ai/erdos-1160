module

public import Erdos1160.DihedralRotationNormal
public import Erdos1160.DihedralThreeLifts
public import Erdos1160.MixedDihedralRotationCount
public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.ThreePointDihedral

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- The mixed-Sylow branch of order three times a power of two, bounded by
a rotation orbit budget and a centralizer budget for its binary kernels. -/
theorem odd_part_three_both_nonnormal_classes_le (a B C : ℕ) (ha : 0 < a)
    [Fact (Nat.Prime 3)]
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) →
      ∃ P : Sylow 3 (frattiniQuotientMulAut N).range, (Nat.card P - 1) / 2 ≤ B)
    (hC : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - 1) →
      ∀ σ : MulAut N, orderOf σ = 3 →
        Nat.card (Subgroup.centralizer ({σ} : Set (MulAut N))) ≤ C) :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      g (2 ^ (a - 1)) * (B * (C * 2 ^ (a - 1 - 2))) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0},
    Nat.card N = 2 ^ (a - 1) ∧ HasNontrivialDihedralRotation N G
  have hcov : gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G)
      (3 * 2 ^ a) ≤ gWith Q (3 * 2 ^ a) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, htwo, hthree⟩
    let P : Sylow 2 G := Classical.choice inferInstance
    obtain ⟨_, hcore, ⟨e⟩⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG
      (fun h => htwo ⟨P, h⟩)
    obtain ⟨e'⟩ := threePointPermMulEquivDihedral
    let N := (P : Subgroup G).normalCore
    let S := extensionOfQuotient N (e.trans e')
    obtain ⟨r, s, hr, hs, hr3, hsr⟩ :=
      odd_part_three_dihedral_lifts S.rightHom S.rightHom_surjective hG
    let d : S.DihedralLifts := ⟨r, s, hr, hs, hr3, hsr⟩
    have hne : S.conjAct d.rotation ≠ 1 := by
      intro h
      exact hthree ⟨Subgroup.zpowers d.rotation, d.normal_zpowers_rotation_iff.mpr h,
        d.card_zpowers_rotation⟩
    exact ⟨hG, FiniteGrp.of N, hcore, S, d, hne⟩
  have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by
    rw [← pow_succ, show a - 1 + 1 = a by omega]
  have hn : 3 * 2 ^ a = 2 ^ (a - 1) * 6 := by rw [hpow]; omega
  apply hcov.trans
  rw [hn]
  apply gWith_by_kernel_le (fun N E => HasNontrivialDihedralRotation N E)
  · rintro N N' E e ⟨S, d, hd⟩
    refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
    change (changeKernel e S).conjAct d.rotation ≠ 1
    rw [changeKernel_conjAct]
    exact fun h => hd ((MulAut.congr e.symm).injective (h.trans (map_one _).symm))
  · intro N hN
    obtain ⟨P, hP⟩ := hB N hN
    have h := gWith_nontrivial_dihedral_rotation_le N hN P (hC N hN)
    rw [hN] at h
    exact h.trans (Nat.mul_le_mul_right _ hP)

end Erdos1160

/-- info: 'Erdos1160.odd_part_three_both_nonnormal_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_three_both_nonnormal_classes_le
