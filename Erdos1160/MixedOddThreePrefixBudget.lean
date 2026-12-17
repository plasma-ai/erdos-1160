module

public import Erdos1160.HigmanBound

/-!
# Numerical bounds for the mixed odd-part-three prefix
-/

@[expose] public section

namespace Erdos1160

/-- An envelope of `L + 2` mixed counts fits the dyadic count at exponent
`m` when the effective upper bound starts at the anchor and the
exponent comparison absorbs the size of the prefix. -/
theorem mixedOddThree_prefix_anchor_le {M C L m A : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ L + 1) (hm : 7 ≤ m)
    (hconst : 128 * (L + 2) * C ≤ 2 ^ A)
    (hgap : higmanExponent (L + 1) + ((L ^ 2 + 2 * L + A : ℕ) : ℝ) ≤ higmanExponent m) :
    128 * (L + 2) * g (2 ^ L) * 2 ^ (L ^ 2 + 3 * L) ≤ g (2 ^ m) := by
  let t : ℕ := L ^ 2 + 3 * L
  have hcoef : (128 : ℝ) * ((L : ℝ) + 2) * C ≤ 2 ^ A := by
    exact_mod_cast hconst
  have hexp : (A : ℝ) + (higmanExponent (L + 1) - L + (t : ℝ)) =
      higmanExponent (L + 1) + ((L ^ 2 + 2 * L + A : ℕ) : ℝ) := by
    dsimp only [t]
    push_cast
    ring
  have hreal : (128 : ℝ) * ((L : ℝ) + 2) * (g (2 ^ L) : ℝ) * 2 ^ t ≤
      (g (2 ^ m) : ℝ) := by
    calc
      _ ≤ 128 * ((L : ℝ) + 2) * (C * (2 : ℝ) ^ (higmanExponent (L + 1) - L)) * 2 ^ t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpower L hM) (by positivity)) (by positivity)
      _ = (128 * ((L : ℝ) + 2) * C) * ((2 : ℝ) ^ (higmanExponent (L + 1) - L) * 2 ^ t) := by
        ac_rfl
      _ ≤ (2 : ℝ) ^ A * ((2 : ℝ) ^ (higmanExponent (L + 1) - L) * 2 ^ t) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (2 : ℝ) ^ ((A : ℝ) + (higmanExponent (L + 1) - L + (t : ℝ))) := by
        simp only [Real.rpow_add two_pos, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ higmanExponent m :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (hexp ▸ hgap)
      _ ≤ (g (2 ^ m) : ℝ) := higman_lower_bound hm
  exact_mod_cast hreal

/-- The prefix with kernel exponents at most 256 fits the dyadic count at exponent 262. -/
theorem mixedOddThree_prefix_anchor_256_le {M : ℕ} (hpower : PowerUpperBound M 7)
    (hM : M ≤ 257) :
    128 * 258 * g (2 ^ 256) * 2 ^ (256 ^ 2 + 3 * 256) ≤ g (2 ^ 262) :=
  mixedOddThree_prefix_anchor_le (A := 18) hpower hM (by decide) (by decide) (by
    norm_num [higmanExponent])

/-- The prefix with kernel exponents at most 512 fits the dyadic count at exponent 518. -/
theorem mixedOddThree_prefix_anchor_512_le {M : ℕ} (hpower : PowerUpperBound M 7)
    (hM : M ≤ 513) :
    128 * 514 * g (2 ^ 512) * 2 ^ (512 ^ 2 + 3 * 512) ≤ g (2 ^ 518) :=
  mixedOddThree_prefix_anchor_le (A := 19) hpower hM (by decide) (by decide) (by
    norm_num [higmanExponent])

end Erdos1160

/-- info: 'Erdos1160.mixedOddThree_prefix_anchor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedOddThree_prefix_anchor_le

/-- info: 'Erdos1160.mixedOddThree_prefix_anchor_256_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedOddThree_prefix_anchor_256_le

/-- info: 'Erdos1160.mixedOddThree_prefix_anchor_512_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedOddThree_prefix_anchor_512_le
