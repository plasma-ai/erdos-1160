module

public import Erdos1160.HigmanSimsSingleExcessFiniteCharts
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-! # A binary abelianization and a shorter finite coefficient-seven count -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The known quartic window converts an exponent endpoint into a lower bound
for the complement of the generating rank. -/
private theorem complement_of_quartic {m d z Z Y : ℕ} (hm : d+z=m) (hstart : 3*Z+Y≤m)
    (hcost : 4377*Z^3≤Y^4) (hgap : ((d:ℝ)-2*z)^4<4377*(z:ℝ)^3) : Z<z := by
  by_contra! h
  have hy : (Y:ℝ)≤(d:ℝ)-2*z := by
    have hr := (Nat.cast_le (α := ℝ)).mpr (show Y+2*z≤d by omega)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hr
    linarith only [hr]
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Y) hy 4
  have h₂ := (Nat.cast_le (α := ℝ)).mpr (Nat.pow_le_pow_left h 3)
  have h₃ := (Nat.cast_le (α := ℝ)).mpr hcost
  push_cast only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at h₂ h₃
  linarith only [hgap,h₁,h₂,h₃]

private theorem DeepOrdinaryThirdMiddleRankRemainder.complement_from {m Z Y : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hm : 6291456≤m)
    (hstart : 3*Z+Y≤m) (hcost : 4377*Z^3≤Y^4) : Z<m-Group.rank G := by
  let d := Group.rank G
  let z := m-d
  have hmid := h.1.1.1.1.1.1.2.1
  have hd : d≤m := by dsimp only [d]; omega
  exact complement_of_quartic (Nat.add_sub_of_le hd) hstart hcost (h.1.2.2.2 hm).1

/-- From this exponent only the binary abelianization survives the pooled logarithmic count. -/
theorem DeepOrdinaryThirdMiddleRankRemainder.binary_abelianization {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m)
    (hm : 12727508≤m) : (Nat.card (Abelianization G)).log2=Group.rank G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  have hz : 4000000≤z := h.complement_from (by omega) (Z := 3999999) (Y := 727511) hm (by decide)
  have hp : ParityMiddleRankRemainder m G := h.1.1
  have hd : 5*z<3*d := by
    by_contra! hlow
    exact hp.2 (hasSimsParityRankBudgetProfile_of_lowRank hG rfl (by omega) (by change 1048576≤z; omega) hlow)
  let a := (Nat.card (Abelianization G)).log2
  have hu : a≤d+1 := by
    by_contra! hlarge
    exact h.2.1 (hasSimsLogProfile_of_two_excess hG (by change 30000≤z; omega) hd.le (show d+2≤a by omega))
  have hne : a≠d+1 := h.not_singleExcess hG hz
  obtain ⟨_,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,_,_,_⟩ := C.exists_outerProfile hG (d := d) rfl (C.weight_le_of_card hG)
  have ha : a=P.height 1 := by dsimp only [a]; rw [W.card_abelianization,Nat.log2_two_pow]
  have hd' := layerSize_le_height P 1
  rw [P.2.1.property] at hd'
  change a=d
  omega

/-- The earlier exclusion for binary first-layer radices finishes the remaining group at this endpoint. -/
theorem not_deepOrdinaryThird_of_single_excess_cutoff {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 30257213721≤m) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  have hz : 10000000000≤m-d :=
    h.complement_from (by omega) (Z := 9999999999) (Y := 257213724) hm (by decide)
  have hA := h.binary_abelianization hG (by omega)
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,he,_,_⟩ := C.exists_outerProfile hG (d := d) rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization,Nat.log2_two_pow] at hA
  have hx : P.firstExcess=0 := by change P.height 1-d=0; change P.height 1=d at hA; omega
  have hp : ParityMiddleRankRemainder m G := h.1.1
  exact hp.1.1.not_binary W S he hG (by omega) le_rfl rfl hz (P.binaryFirst_of_zero_firstExcess hx)

/-- The full binary count has coefficient nine beyond the single-excess cutoff. -/
theorem powerUpperBound_single_excess_finite : PowerUpperBound 30257213722 9 := by
  apply powerUpperBound_of_nonabelian (C := 8) (by decide)
  apply nonabelianPowerBound_of_middleRank (C := 2) (by decide)
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from
    (M := 30257213722) (C := 0) (by decide) (fun _ _ => False)
  · intro n hn
    simpa only [or_false] using gWith_simsLogProfile_le_higman hn
  · intro n hn _
    have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ (DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ False)}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,h,_⟩
      exact not_deepOrdinaryThird_of_single_excess_cutoff hG (by omega) h
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- Below the unconditional cutoff, the existing seven allowances only need to count
binary abelianizations after exponent 12727507. -/
theorem powerUpperBound_257_sixteen_of_single_excess_finite
    (h : ∀ n, 256≤n → n<30257213721 →
      (gWith (fun G => AtMostOneExcessMiddleRankRemainder n G ∧
        (12727508≤n → (Nat.card (Abelianization G)).log2=Group.rank G)) (2^n):ℝ)
        ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) : PowerUpperBound 257 16 := by
  apply powerUpperBound_257_sixteen_of_at_most_one_excess
  intro n hn _
  have hdeep {G : FiniteGrp.{0}} (hr : AtMostOneExcessMiddleRankRemainder n G) :
      DeepOrdinaryThirdMiddleRankRemainder n G := hr.1.1.1.1.1.1.1.1
  by_cases hs : n<30257213721
  · apply le_trans _ (h n hn hs)
    apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
    exact fun G hG hr => ⟨hr,fun hm => (hdeep hr).binary_abelianization hG hm⟩
  · have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ AtMostOneExcessMiddleRankRemainder n G}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,hr⟩
      exact not_deepOrdinaryThird_of_single_excess_cutoff hG (by omega) (hdeep hr)
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_single_excess_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_single_excess_finite

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_single_excess_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_single_excess_finite
