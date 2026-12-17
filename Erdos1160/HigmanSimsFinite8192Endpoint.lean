module

public import Erdos1160.HigmanSimsFiniteComplementEndpoint
import Erdos1160.HigmanSimsFiniteMixedTailCharts
import Erdos1160.HigmanSimsParityRankUnion

/-! # Finite power bounds from rank-complement counts -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The logarithmic and parity counts cover all ranks from complement 8192. -/
theorem not_deepOrdinaryThird_of_finite_complement_ge_8192 {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 8192≤m-Group.rank G) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 8192≤z at hz
  have hp : ParityMiddleRankRemainder m G := h.1.1
  by_cases hlo : 10*d≤17*z
  · exact hp.2 (hasSimsParityRankBudgetProfile_of_intermediateRank hG rfl hz hlo)
  by_cases hband : 389*z≤200*d ∧ 200*d≤411*z
  · exact not_deepOrdinaryThird_of_finite_8192_critical_band hG hz hband.1 hband.2 h
  have hmid := hp.1.1.1.1.2.1
  have hhi : d≤5*z := by dsimp only [d,z]; omega
  have hfar : 200*d≤389*z ∨ 411*z≤200*d := by omega
  exact h.2.1 (hasSimsLogProfile_of_finite_upper_rank_off_band hG hz
    (show 17*z≤10*d by omega) hhi hfar)

/-- All ranks are covered from exponent 30428 onward. -/
theorem not_deepOrdinaryThird_of_finite_8192_endpoint {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 30428≤m) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  by_cases hz : 8192≤m-Group.rank G
  · exact not_deepOrdinaryThird_of_finite_complement_ge_8192 hG hz
  · exact not_deepOrdinaryThird_of_finite_complement_lt_8192 hG hm (by omega)

private theorem powerUpperBound_of_empty_deepOrdinaryThird {M : ℕ} (hM : 257≤M)
    (hcover : ∀ n, M≤n+1 → ∀ G : FiniteGrp.{0}, Nat.card G=2^n → ¬ DeepOrdinaryThirdMiddleRankRemainder n G) :
    PowerUpperBound M 9 := by
  apply powerUpperBound_of_nonabelian (C := 8) (by omega)
  apply nonabelianPowerBound_of_middleRank (C := 2) hM
  rw [← max_eq_right hM]
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from
    (M := M) (C := 0) hM (fun _ _ => False)
  · intro n hn
    simpa only [or_false] using gWith_simsLogProfile_le_higman hn
  · intro n hn _
    have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ (DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ False)}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,h,_⟩
      exact hcover n hn G hG h
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- The coefficient-nine bound obtained from the full range of complements at least 8192. -/
theorem powerUpperBound_finite_8192_endpoint : PowerUpperBound 30429 9 :=
  powerUpperBound_of_empty_deepOrdinaryThird (by decide)
    (fun _ hn _ hG => not_deepOrdinaryThird_of_finite_8192_endpoint hG (by omega))

/-- At exponent 25017 the intermediate range already has enough squared rank deficit. -/
theorem not_deepOrdinaryThird_of_finite_6144_endpoint {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 25017≤m) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let d := Group.rank G
  let z := m-d
  by_cases hz : 8192≤z
  · exact not_deepOrdinaryThird_of_finite_complement_ge_8192 hG hz h
  by_cases hz' : 6144≤z
  · have hdm : d≤m := by dsimp only [z] at hz'; omega
    have hdz : d+z=m := Nat.add_sub_of_le hdm
    have hp : ParityMiddleRankRemainder m G := h.1.1
    have hmid := hp.1.1.1.1.2.1
    have hhi : d≤5*z := by dsimp only [d,z]; omega
    have hmin : (444:ℝ)≤(d:ℝ)-2*z := by
      have hn : (444:ℝ)+2*z≤d := by exact_mod_cast (show 444+2*z≤d by omega)
      linarith only [hn]
    have hzmax : (z:ℝ)≤8191 := by exact_mod_cast (show z≤8191 by omega)
    have hgap : (24:ℝ)*z≤((d:ℝ)-2*z)^2 := by
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤444) hmin 2,hzmax]
    exact h.2.1 (hasSimsLogProfile_of_finite_upper_rank_tail_from_6144 hG hz'
      (show 17*z≤10*d by omega) hhi (Or.inl hgap))
  · exact not_deepOrdinaryThird_of_finite_complement_lt_6144 hG (by omega)
      (show z<6144 by omega) h

/-- The coefficient-nine bound uses the intermediate rank deficit from exponent 25017. -/
theorem powerUpperBound_finite_6144_endpoint : PowerUpperBound 25018 9 :=
  powerUpperBound_of_empty_deepOrdinaryThird (by decide)
    (fun _ hn _ hG => not_deepOrdinaryThird_of_finite_6144_endpoint hG (by omega))

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_finite_8192_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_finite_8192_endpoint

/-- info: 'Erdos1160.powerUpperBound_finite_6144_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_finite_6144_endpoint
