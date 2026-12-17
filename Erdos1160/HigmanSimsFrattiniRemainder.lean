module

public import Erdos1160.HigmanSimsFrattiniRankUnion
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-!
# The eventual remainder with nonbinary abelianization
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The cubic rank deficit pays for the raw profile when the rank is far
enough from the critical value. All radix exponents are allowed. -/
theorem Higman.SimsOuterProfile.Witness.exponent_le_of_rank_gap {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G] (W : P.Witness G)
    (hc : 3 ≤ c) (hd : d ≤ m)
    (hgap : 189*(m:ℝ)+27*P.coreSize*(m-d:ℕ) ≤ ((d:ℝ)-2*(m-d:ℕ))^2) :
    (P.totalExponent : ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 := by
  let z := m-d
  let s := P.coreSize
  let H := P.tailHeight
  let r := P.layout.layerSize 2
  let T := P.higherPairs
  have hm : d+z=m := Nat.add_sub_of_le hd
  have h := W.totalExponent_add_firstExcess_le hc
  have hH : H^2 ≤ z^2 := (height_pair_bounds (P := P) hc).1
  have hcost : 2*(r*H+T) ≤ z^2 := (height_pair_bounds (P := P) hc).2.1
  have hbase : P.totalExponent ≤ z*d.choose 2+d*z+s*(r*H+T)+H^2 :=
    le_trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) h
  have hraw : 2*P.totalExponent ≤ 2*z*d.choose 2+2*d*z+s*z^2+2*z^2 := by
    nlinarith only [hbase,hH,Nat.mul_le_mul_left s hcost]
  have hR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hm' : (d:ℝ)+z=m := by exact_mod_cast hm
  change 189*(m:ℝ)+27*s*z ≤ ((d:ℝ)-2*z)^2 at hgap
  have hbig := mul_le_mul_of_nonneg_right hgap (show (0:ℝ) ≤ 4*d+z by positivity)
  rw [← hm'] at hbig ⊢
  have hsd : (0:ℝ) ≤ (s:ℝ)*z*d := by positivity
  have hdz : (0:ℝ) ≤ (d:ℝ)*z := by positivity
  nlinarith only [hR,hbig,hsd,hdz,sq_nonneg (d:ℝ),sq_nonneg (z:ℝ)]

/-- The middle-rank groups beyond the pooled Frattini profile estimate. -/
def FrattiniMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  LowRankMiddleRankRemainder m G ∧ ¬ HasSimsFrattiniRankBudgetProfile m G

theorem FrattiniMiddleRankRemainder.rank_gap_lt {m d c : ℕ} {G : FiniteGrp.{0}}
    {P : SimsOuterProfile m d c} (h : FrattiniMiddleRankRemainder m G) (W : P.Witness G)
    (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m) :
    ((d:ℝ)-2*(m-d:ℕ))^2 < 189*(m:ℝ)+27*P.coreSize*(m-d:ℕ) := by
  by_contra! hgap
  exact h.2 ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,Or.inl (W.exponent_le_of_rank_gap hc hd hgap)⟩

/-- With a single extra bit in the abelianization, any surviving group has
rank above five eighths of the order exponent and misses the large-core gap. -/
theorem FrattiniMiddleRankRemainder.singleExcess_rank_core {m d c : ℕ} {G : FiniteGrp.{0}}
    [Group.IsNilpotent G] {P : SimsOuterProfile m d c} (h : FrattiniMiddleRankRemainder m G)
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize=S.flag.length)
    (hG : Nat.card G=2^m) (hd : Group.rank G=d) (hc : 3 ≤ c) (hcm : c ≤ m)
    (hz : 1048576 ≤ m-d) (hA : Nat.card (Abelianization G)=2^(d+1)) :
    5*(m-d)<3*d ∧ (P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2) := by
  have h₂ := W.radix_one_of_card_abelianization_eq_twice_min hG hd hA (i := 2) le_rfl
  have hi : 5*(m-d)<3*d := by
    by_contra! hlo
    exact h.2 (hasSimsFrattiniRankBudgetProfile_of_elementarySecond_below W S hcore hG hd hc hcm h₂ hz hlo)
  refine ⟨hi,?_⟩
  by_contra! hlarge
  exact h.2 ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,Or.inr ⟨S,hcore,h₂,by omega,hlarge.2,Or.inl hi.le⟩⟩

/-- All surviving groups with one extra abelianization bit lie in a rank
window of width at most a constant times the three-quarter power of the
order complement. The conclusion depends only on the group and its order. -/
theorem FrattiniMiddleRankRemainder.singleExcess_rank_window {m : ℕ} {G : FiniteGrp.{0}}
    (h : FrattiniMiddleRankRemainder m G) (hG : Nat.card G=2^m) (hm : 6291456 ≤ m)
    (hA : Nat.card (Abelianization G)=2^(Group.rank G+1)) :
    let d := Group.rank G
    let z := m-d
    5*z<3*d ∧ ((d:ℝ)-2*z)^4 < 2304*(z:ℝ)^3 := by
  intro d z
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,he,_,_⟩ := C.exists_outerProfile hG rfl (C.weight_le_of_card hG)
  have hmid := h.1.1.1.2.1
  have hmz : m ≤ 6*z := by dsimp only [z,d]; omega
  have hz : 1048576 ≤ z := by omega
  have hc : 3 ≤ m := by omega
  obtain ⟨hrank,hcore⟩ := h.singleExcess_rank_core W S he hG rfl hc le_rfl hz hA
  have hr : P.layout.layerSize 2 ≤ z := by
    have hs := first_excess_split (P := P) hc
    have hr := layerSize_le_height P 2
    dsimp only [z,d]; omega
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) hr hcore
  have hd : d ≤ m := by dsimp only [z] at hz; omega
  have hg := h.rank_gap_lt W hd hc le_rfl
  change ((d:ℝ)-2*z)^2 < 189*(m:ℝ)+27*P.coreSize*z at hg
  have hmR : (m:ℝ) ≤ 6*z := by exact_mod_cast hmz
  have hzR : (1048576:ℝ) ≤ z := by exact_mod_cast hz
  have hsR : (P.coreSize:ℝ)^2 ≤ 3*z := by exact_mod_cast hs
  have hcoef : (1134+27*(P.coreSize:ℝ))^2 ≤ 2304*z := by
    nlinarith only [sq_nonneg (27*(P.coreSize:ℝ)-32*1134),hsR,hzR]
  have hdelta : ((d:ℝ)-2*z)^2 < (1134+27*(P.coreSize:ℝ))*z := by nlinarith only [hg,hmR]
  have h₂ := mul_self_lt_mul_self (sq_nonneg ((d:ℝ)-2*z)) hdelta
  refine ⟨hrank,?_⟩
  nlinarith only [h₂,mul_le_mul_of_nonneg_right hcoef (sq_nonneg (z:ℝ))]

/-- The unresolved group count retains the previous two Higman terms.
Groups with one extra abelianization bit occur only in the displayed rank
window. -/
theorem nonabelianMiddleRankPowerBound_of_frattini_remainder {M C : ℕ}
    (h : ∀ n, M ≤ n+1 → (gWith (fun G => FrattiniMiddleRankRemainder n G ∧
        2^Group.rank G < Nat.card (Abelianization G) ∧
        (Nat.card (Abelianization G)=2^(Group.rank G+1) →
          let d := Group.rank G
          let z := n-d
          5*z<3*d ∧ ((d:ℝ)-2*z)^4 < 2304*(z:ℝ)^3)) (2^n) : ℝ) ≤
        C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound (max 60000000001 M) (C+2) := by
  let O (n : ℕ) (G : FiniteGrp.{0}) :=
    HasSimsOrderedMixedProfile n G ∨ HasSimsFirstHeightProfile n G ∨ HasSimsRawBreadthPairs n G ∨
    HasSimsTerminalProjectionWindow n G ∨ HasSimsCommonFirstDepth n G ∨ HasSimsHighProjectionDepth n G
  let B (n : ℕ) (G : FiniteGrp.{0}) :=
    (HasSimsSmallCoreUnitTailProfile n G ∨ HasSimsSmallCoreLongDoubleFourth n G) ∨
      HasSimsFourthHeightAtFour n G ∨ O n G
  rw [← show max 257 (max 60000000001 M) = max 60000000001 M by omega]
  refine nonabelianMiddleRankPowerBound_of_two_counted_families HasSimsFrattiniRankBudgetProfile B
    (fun n hn => gWith_simsFrattiniRankBudgetProfile_le_higman (by omega : 100 ≤ n)) ?_ ?_
  · intro n hn
    apply gWith_simsSmallCoreTails_or_family_le_higman_of_double (by omega : 16 ≤ n)
      (fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
    have hc := gWith_le_add_of_cover (2^n) (P := fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
      (Q := HasSimsFourthHeightAtFour n) (R := O n) (fun _ hG => hG)
    calc
      _ ≤ (gWith (HasSimsFourthHeightAtFour n) (2^n) : ℝ)+gWith (O n) (2^n) := by exact_mod_cast hc
      _ ≤ _ := (add_le_add (gWith_simsFourthHeightAtFour_le_higman n)
        (gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman n)).trans_eq (by ring)
  · intro n hn
    refine le_trans ?_ (h n (by omega))
    apply (Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover ?_)
    rintro G hG ⟨hmid,ha,hb⟩
    have hprev : ¬ HasSimsRankBudgetProfile n G := fun hold => ha (hold.frattini hG)
    have hR : FrattiniMiddleRankRemainder n G :=
      ⟨⟨⟨hmid,fun hold => hprev (hasSimsRankBudgetProfile_of_offCritical_or_variableWedge hG hold),hb⟩,hprev⟩,ha⟩
    exact ⟨hR,hR.1.lt_card_abelianization hG (by omega),hR.singleExcess_rank_window hG (by omega)⟩

end Erdos1160

/--
info: 'Erdos1160.FrattiniMiddleRankRemainder.singleExcess_rank_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FrattiniMiddleRankRemainder.singleExcess_rank_window

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_frattini_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_frattini_remainder
