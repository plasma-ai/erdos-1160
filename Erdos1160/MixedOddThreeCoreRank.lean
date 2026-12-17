module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.MixedOddPartThree

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- Both Sylow subgroups are nonnormal, and a Sylow two-core has the specified order and rank. -/
def HasMixedOddThreeCoreRank (n r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G ∧
    ∃ P : Sylow 2 G, Nat.card (P : Subgroup G).normalCore = 2 ^ n ∧
      Group.rank (P : Subgroup G).normalCore = r

private theorem oddPartThree_order (n : ℕ) : 3 * 2 ^ (n + 1) = 2 ^ n * 6 := by
  rw [pow_succ]
  omega

/-- The Sylow two-core gives a dihedral extension whose rotation acts nontrivially. -/
theorem has_nontrivial_dihedral_rotation_of_both_nonnormal_on_core {n : ℕ}
    {G : FiniteGrp.{0}} (hG : Nat.card G = 2 ^ n * 6)
    (htwo : ¬ HasNormalSylowTwo G) (hthree : ¬ HasNormalPrime 3 G) (P : Sylow 2 G) :
    HasNontrivialDihedralRotation (P : Subgroup G).normalCore G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG' : Nat.card G = 3 * 2 ^ (n + 1) := hG.trans (oddPartThree_order n).symm
  obtain ⟨_, _, ⟨e⟩⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG'
    (fun hP => htwo ⟨P, hP⟩)
  obtain ⟨e'⟩ := threePointPermMulEquivDihedral
  let N := (P : Subgroup G).normalCore
  let S := extensionOfQuotient N (e.trans e')
  obtain ⟨b, c, hb, hc, hb3, hcb⟩ :=
    odd_part_three_dihedral_lifts S.rightHom S.rightHom_surjective hG'
  let d : S.DihedralLifts := ⟨b, c, hb, hc, hb3, hcb⟩
  have hne : S.conjAct d.rotation ≠ 1 := by
    intro hrot
    exact hthree ⟨Subgroup.zpowers d.rotation, d.normal_zpowers_rotation_iff.mpr hrot,
      d.card_zpowers_rotation⟩
  exact ⟨S, d, hne⟩

/-- A mixed group of the specified core rank lies in the corresponding dihedral extension family. -/
theorem has_nontrivial_dihedral_rotation_of_hasMixedOddThreeCoreRank {n r : ℕ}
    {G : FiniteGrp.{0}} (hG : Nat.card G = 2 ^ n * 6) (h : HasMixedOddThreeCoreRank n r G) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧ Group.rank N = r ∧
      HasNontrivialDihedralRotation N G := by
  obtain ⟨htwo, hthree, P, hcore, hrank⟩ := h
  exact ⟨FiniteGrp.of (P : Subgroup G).normalCore, hcore, hrank,
    has_nontrivial_dihedral_rotation_of_both_nonnormal_on_core hG htwo hthree P⟩

/-- Every group in the mixed Sylow branch has a Sylow two-core of rank at most its order exponent. -/
theorem exists_hasMixedOddThreeCoreRank_of_both_nonnormal {n : ℕ}
    {G : FiniteGrp.{0}} (hG : Nat.card G = 2 ^ n * 6)
    (htwo : ¬ HasNormalSylowTwo G) (hthree : ¬ HasNormalPrime 3 G) :
    ∃ r ≤ n, HasMixedOddThreeCoreRank n r G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  have hG' : Nat.card G = 3 * 2 ^ (n + 1) := hG.trans (oddPartThree_order n).symm
  obtain ⟨_, hcore, _⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG'
    (fun hP => htwo ⟨P, hP⟩)
  have hcard : Nat.card (P : Subgroup G).normalCore = 2 ^ n := by
    simpa only [Nat.add_sub_cancel] using hcore
  exact ⟨_, rank_le_of_card_two_pow (P : Subgroup G).normalCore hcard, htwo, hthree, P, hcard, rfl⟩

end Erdos1160

/-- info: 'Erdos1160.has_nontrivial_dihedral_rotation_of_hasMixedOddThreeCoreRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.has_nontrivial_dihedral_rotation_of_hasMixedOddThreeCoreRank

/-- info: 'Erdos1160.exists_hasMixedOddThreeCoreRank_of_both_nonnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_hasMixedOddThreeCoreRank_of_both_nonnormal

/-- info: 'Erdos1160.has_nontrivial_dihedral_rotation_of_both_nonnormal_on_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.has_nontrivial_dihedral_rotation_of_both_nonnormal_on_core
