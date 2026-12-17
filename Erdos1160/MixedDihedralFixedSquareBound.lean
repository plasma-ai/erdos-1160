module

public import Erdos1160.MixedClassTwoFixedSquareLowThreshold
public import Erdos1160.MixedDihedralFixedSquareCount
public import Erdos1160.ReflectionFixedSquareCount

/-!
# The fixed-square bound for dihedral extensions

The lift count discharges the finite-group input of the weighted
dihedral fiber estimate.
-/

@[expose] public section

namespace Erdos1160

local instance mixedDihedralFixedSquareBoundPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Prescribed-square lifts satisfy the rank-weighted bound in binary
coordinates for the elementary quotient. -/
theorem fixedSquareBinaryLiftBound_of_card_two_pow (N : Type*) [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n)
    (q : (N ⧸ exponentTwoLayer (⊤ : Subgroup N)) ≃*
      Multiplicative (Fin (Group.rank N) → ZMod 2)) :
    FixedSquareBinaryLiftBound n (Group.rank N) q := by
  intro A hA x
  simpa only [FixedSquareBinaryLifts, Module.finrank_fin_fun] using
    card_fixed_square_binary_lifts_le N hN q A hA x

/-- The unconditional fixed-rotation fiber bound over a finite two-group. -/
theorem gWith_dihedralLifts_fixed_rotation_fixed_square_le (N : Type) [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) (σ : MulAut N) :
    let d := Group.rank N
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ l : S.DihedralLifts, S.conjAct l.rotation = σ) (Nat.card N * 6) ≤
      4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n := by
  have hP : IsPGroup 2 N := IsPGroup.of_card hN
  obtain ⟨q⟩ := exists_exponentTwoLayerQuotient_mulEquiv_rank hP
  have hdiv := (exponentTwoLayer (⊤ : Subgroup N)).index_dvd_card
  rw [index_exponentTwoLayer_top_of_isPGroup hP, hN] at hdiv
  have hd := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
  exact gWith_dihedralLifts_fixed_rotation_weighted_le N hN hd q
    (fixedSquareBinaryLiftBound_of_card_two_pow N hN q) σ

/-- The unconditional fixed-kernel mixed dihedral count at the kernel's
generator rank. -/
theorem gWith_nontrivial_dihedral_rotation_fixed_square_le (N : Type) [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) :
    let d := Group.rank N
    let s := (Higman.glCard d).factorization 3
    gWith (HasNontrivialDihedralRotation N) (Nat.card N * 6) ≤
      ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) := by
  obtain ⟨q⟩ := exists_exponentTwoLayerQuotient_mulEquiv_rank (IsPGroup.of_card hN)
  exact gWith_nontrivial_dihedral_rotation_fixed_square_lift_rank_le N hN q
    (fixedSquareBinaryLiftBound_of_card_two_pow N hN q)

/-- The fixed-square count fits the Higman gap in the stated rank range. -/
theorem gWith_nontrivial_dihedral_rotation_fixed_square_exponent_le
    (N : Type) [Group N] [Finite N] {n : ℕ} (hN : Nat.card N = 2 ^ n)
    (hn : 512 ≤ n) (hrank : 40 * Group.rank N ≤ 33 * n) :
    (gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 11 * (n : ℝ)) := by
  let d := Group.rank N
  let s := (Higman.glCard d).factorization 3
  have hcount : gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) ≤
      ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) := by
    simpa only [hN] using gWith_nontrivial_dihedral_rotation_fixed_square_le N hN
  calc
    _ ≤ ((((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    _ ≤ _ := mixed_class_two_fixed_square_lift_weight_le hn hrank
      (Higman.factorization_glCard_three_le d)

/-- From binary core exponent 253, the fixed-square count covers ranks up
to twenty-one twenty-fifths of the exponent. -/
theorem gWith_nontrivial_dihedral_rotation_fixed_square_253_le
    (N : Type) [Group N] [Finite N] {n : ℕ} (hN : Nat.card N = 2 ^ n)
    (hn : 253 ≤ n) (hrank : 25 * Group.rank N ≤ 21 * n) :
    (gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ)) := by
  let d := Group.rank N
  let s := (Higman.glCard d).factorization 3
  have hcount : gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) ≤
      ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) := by
    simpa only [hN] using gWith_nontrivial_dihedral_rotation_fixed_square_le N hN
  calc
    _ ≤ ((((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    _ ≤ _ := mixed_class_two_fixed_square_lift_weight_253_le hn hrank
      (Higman.factorization_glCard_three_le d)

/-- The fixed-square count from core exponent 257. -/
theorem gWith_nontrivial_dihedral_rotation_fixed_square_low_threshold_le
    (N : Type) [Group N] [Finite N] {n : ℕ} (hN : Nat.card N = 2 ^ n)
    (hn : 257 ≤ n) (hrank : 25 * Group.rank N ≤ 21 * n) :
    (gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ)) :=
  gWith_nontrivial_dihedral_rotation_fixed_square_253_le N hN (by omega) hrank

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedralLifts_fixed_rotation_fixed_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedralLifts_fixed_rotation_fixed_square_le

/-- info: 'Erdos1160.gWith_nontrivial_dihedral_rotation_fixed_square_exponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_dihedral_rotation_fixed_square_exponent_le

/-- info: 'Erdos1160.gWith_nontrivial_dihedral_rotation_fixed_square_253_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_dihedral_rotation_fixed_square_253_le
