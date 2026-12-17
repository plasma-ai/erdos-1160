module

public import Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsTerminalMixedWindow

/-!
# Retain the strict higher-weight pair sum in the raw breadth budget
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- The breadth credit pays for pairs of strictly different higher weights
and for the mixed terms starting at weight two. -/
structure SimsRawBreadthPairWindow (P : SimsOuterProfile m d c) : Prop where
  cutoff : 3 ≤ c
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  heightBound : 1024 ≤ m-d
  lower : 19*(m-d) ≤ 10*d
  upper : 10*d ≤ 21*(m-d)
  budget :
    let z := m-d
    let r := P.layout.layerSize 2
    let H := z-r
    (P.coreSize+1)*(r*H+P.higherPairs)+5*z^2 ≤ (d-P.coreSize).choose 2*P.totalBreadth

private theorem twice_higherPairs_le (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    2*P.higherPairs ≤ (m-d-P.layout.layerSize 2)^2 := by
  have h := simsHigherHeightPairs_le_half P.height c
  rw [P.sum_height_ge_three h₁ h₂] at h
  simpa only [SimsOuterProfile.higherPairs, Nat.mul_comm 2] using
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp h

theorem SimsRawBreadthDepthWindow.toPairWindow (S : SimsRawBreadthDepthWindow P) :
    SimsRawBreadthPairWindow P := by
  refine ⟨S.cutoff,S.binaryFirst,S.binarySecond,S.heightBound,S.lower,S.upper,?_⟩
  let z := m-d
  let r := P.layout.layerSize 2
  let H := z-r
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement S.cutoff S.binaryFirst S.binarySecond
  have hzr : r+H=z := by dsimp only [H]; omega
  have hT : 2*P.higherPairs ≤ H^2 := twice_higherPairs_le S.binaryFirst S.binarySecond
  have hpair : r*H+P.higherPairs ≤ z*H := by
    rw [← hzr,Nat.add_mul]
    nlinarith only [hT]
  have h := Nat.add_le_add_right (Nat.mul_le_mul_left (P.coreSize+1) hpair) (5*z^2)
  rw [← Nat.mul_assoc (P.coreSize+1) z H] at h
  exact h.trans S.budget

namespace SimsRawBreadthPairWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsRawBreadthPairWindow P) (W : P.Witness G)

include S W in
theorem exponent_margin :
    (P.totalExponent : ℝ) + ((m-d : ℕ) : ℝ)^2/3 ≤ higmanExponent (m+1)-m-m := by
  let z := m-d
  let r := P.layout.layerSize 2
  let H := z-r
  let s := P.coreSize
  let B := P.totalBreadth
  let Q := (d-s).choose 2
  have hz : 1024 ≤ z := S.heightBound
  have hlo : 19*z ≤ 10*d := S.lower
  have hhi : 10*d ≤ 21*z := S.upper
  have hm : m=d+z := by dsimp only [z] at *; omega
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement S.cutoff S.binaryFirst S.binarySecond
  have hzr : z=r+H := by dsimp only [H]; omega
  have hsaved : (s+1)*(r*H+P.higherPairs)+5*z^2 ≤ Q*B := S.budget
  have hc : P.totalExponent+Q*B ≤ z*(d.choose 2-r)+d*z+(s+1)*(r*H+P.higherPairs) :=
    W.totalExponent_add_breadth_le_pairs S.cutoff S.binaryFirst S.binarySecond
  have hNat : P.totalExponent+5*z^2 ≤ z*d.choose 2+d*z := by
    have := Nat.mul_le_mul_left z (Nat.sub_le (d.choose 2) r)
    omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hNat
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_choose_two] at hR
  have hh' : 10*(d:ℝ) ≤ 21*z := by exact_mod_cast hhi
  have hsq : (d:ℝ)^2 ≤ (21*(z:ℝ)/10)^2 := by
    rw [sq,sq]; apply mul_le_mul <;> linarith only [hh',Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) z]
  have hd : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hh := SimsTerminalProjectionWindow.numeric_margin hz hlo hhi hzr (E := P.totalExponent)
    (by nlinarith only [hR,hsq,hd,Nat.cast_nonneg (α := ℝ) r,sq_nonneg (z:ℝ)])
  change (P.totalExponent:ℝ)+(z:ℝ)^2/3 ≤ _
  conv_rhs => rw [hm]
  simpa only [Nat.cast_add] using hh

include S in
theorem gWith_le :
    (gWith (fun G => Nonempty (P.Witness G)) (2^m) : ℝ) ≤
      (2:ℝ)^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  classical
  let T := {G : FiniteGrp.{0} | Nat.card G = 2^m ∧ Nonempty (P.Witness G)}
  by_cases hn : T.Nonempty
  case neg =>
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    unfold gWith
    change ((Quotient.mk _ '' T).ncard : ℝ) ≤ _
    rw [he, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨G,hG,⟨W⟩⟩ := hn
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have h := (Nat.cast_le (α := ℝ)).mpr (gWith_simsOuterProfile_le P (by have := S.cutoff; omega))
  push_cast only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [← Real.rpow_natCast] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_sub_iff_add_le.mpr (S.exponent_margin W)))

end SimsRawBreadthPairWindow

/-- When at least half the order complement is above weight two, one occupied
successor per six higher marks suffices. Above three quarters, one per sixteen
suffices. The core hypothesis is the numerical complement of the large-core
count in the middle-rank window. -/
theorem simsRawBreadthPairWindow_of_depth (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d)
    (hhi : 10*d ≤ 21*(m-d)) (hcore : P.coreSize ≤ 95 ∨ 2*P.coreSize ≤ P.layout.layerSize 2+7)
    (hw : ((m-d) ≤ 2*(m-d-P.layout.layerSize 2) ∧ m-d-P.layout.layerSize 2 ≤ 6*P.totalBreadth) ∨
      (3*(m-d) ≤ 4*(m-d-P.layout.layerSize 2) ∧ m-d-P.layout.layerSize 2 ≤ 16*P.totalBreadth)) :
    SimsRawBreadthPairWindow P := by
  refine ⟨hc,h₁,h₂,hz,hlo,hhi,?_⟩
  let z := m-d
  let r := P.layout.layerSize 2
  let H := z-r
  let s := P.coreSize
  let Q := (d-s).choose 2
  let B := P.totalBreadth
  let U := r*H+P.higherPairs
  have hz' : 1024 ≤ z := hz
  have hd : 19*z ≤ 10*d := hlo
  have hs : s ≤ 95 ∨ 2*s ≤ r+7 := hcore
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hzr : r+H=z := by dsimp only [H]; omega
  have hT : 2*P.higherPairs ≤ H^2 := twice_higherPairs_le h₁ h₂
  have hpair : 2*U+H^2 ≤ 2*z*H := by
    dsimp only [U]
    rw [← hzr]
    nlinarith only [hT]
  have hzR : (1024:ℝ) ≤ z := by exact_mod_cast hz'
  have hbase := mul_nonneg (sub_nonneg.mpr hzR) (show 0 ≤ (z:ℝ) by positivity)
  change (s+1)*U+5*z^2 ≤ Q*B
  rcases hw with ⟨hh,hb⟩ | ⟨hh,hb⟩
  · change z ≤ 2*H at hh
    change H ≤ 6*B at hb
    have hcore' : 100*(s+1) ≤ 26*z := by omega
    have hsd : s ≤ d := by omega
    have hdiff : 13*(z:ℝ) ≤ 8*(d-(s:ℝ)) := by
      have h : 13*(z:ℝ)+8*s ≤ 8*d := by exact_mod_cast (show 13*z+8*s ≤ 8*d by omega)
      linarith only [h]
    have hp : (13*(z:ℝ)/8)*(13*z/8-1) ≤ (d-(s:ℝ))*(d-s-1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (sub_nonneg.mpr (by exact_mod_cast hsd))
    have hq : 13*z^2 ≤ 10*Q := by
      have h : 13*(z:ℝ)^2 ≤ 10*((d-s).choose 2 : ℕ) := by
        rw [Nat.cast_choose_two,Nat.cast_sub hsd]
        nlinarith only [hp,hbase]
      exact_mod_cast h
    have hu : 4*U ≤ 3*(z*H) := by
      have hhh := Nat.mul_le_mul_right H hh
      nlinarith only [hpair,hhh]
    have hcost := Nat.mul_le_mul hcore' hu
    have hcredit := Nat.mul_le_mul hq hb
    have hreserve := Nat.mul_le_mul_left (z^2) (show 512 ≤ H by omega)
    nlinarith only [hcost,hcredit,hreserve]
  · change 3*z ≤ 4*H at hh
    change H ≤ 16*B at hb
    have hcore' : 100*(s+1) ≤ 13*z := by omega
    have hsd : s ≤ d := by omega
    have hdiff : 53*(z:ℝ) ≤ 30*(d-(s:ℝ)) := by
      have h : 53*(z:ℝ)+30*s ≤ 30*d := by exact_mod_cast (show 53*z+30*s ≤ 30*d by omega)
      linarith only [h]
    have hp : (53*(z:ℝ)/30)*(53*z/30-1) ≤ (d-(s:ℝ))*(d-s-1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (sub_nonneg.mpr (by exact_mod_cast hsd))
    have hq : 31*z^2 ≤ 20*Q := by
      have h : 31*(z:ℝ)^2 ≤ 20*((d-s).choose 2 : ℕ) := by
        rw [Nat.cast_choose_two,Nat.cast_sub hsd]
        nlinarith only [hp,hbase]
      exact_mod_cast h
    have hu : 8*U ≤ 5*(z*H) := by
      have hhh := Nat.mul_le_mul_right H hh
      nlinarith only [hpair,hhh]
    have hcost := Nat.mul_le_mul hcore' hu
    have hcredit := Nat.mul_le_mul hq hb
    have hreserve := Nat.mul_le_mul_left (z^2) (show 768 ≤ H by omega)
    nlinarith only [hcost,hcredit,hreserve]

/-- A realized profile satisfying the strict higher-weight pair budget. -/
def HasSimsRawBreadthPairs (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d c : ℕ) (P : SimsOuterProfile m d c) (_W : P.Witness G), c ≤ m ∧ SimsRawBreadthPairWindow P

theorem HasSimsRawBreadthDepth.toPairs {G : FiniteGrp.{0}} (h : HasSimsRawBreadthDepth m G) :
    HasSimsRawBreadthPairs m G := by
  obtain ⟨d,c,P,W,hcm,S⟩ := h
  exact ⟨d,c,P,W,hcm,S.toPairWindow⟩

/-- The depth and occupied-layer conditions cover charts with every intrinsic
least-core size. The raw branch also admits wider layers of high breadth. -/
theorem rawBreadthPairs_or_largeLeastCore_of_occupied {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hw : ((m-d) ≤ 2*(m-d-P.layout.layerSize 2) ∧ m-d-P.layout.layerSize 2 ≤ 6*P.occupiedSuccessors) ∨
      (3*(m-d) ≤ 4*(m-d-P.layout.layerSize 2) ∧ m-d-P.layout.layerSize 2 ≤ 16*P.occupiedSuccessors)) :
    HasSimsRawBreadthPairs m G ∨ HasSimsLargeLeastCoreProfile m G := by
  by_cases hlarge : 96 ≤ P.coreSize ∧ P.layout.layerSize 2+6 ≤ 2*(P.coreSize-1)
  · have S' : SimsLargeLeastCoreShape P := ⟨by omega,h₁,h₂,hlarge.1,hlarge.2⟩
    exact Or.inr ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,S,S',hcore⟩
  · have hs : P.coreSize ≤ 95 ∨ 2*P.coreSize ≤ P.layout.layerSize 2+7 := by omega
    have hB := W.occupiedSuccessors_le_totalBreadth
    refine Or.inl ⟨d,c,P,W,hcm,simsRawBreadthPairWindow_of_depth hc h₁ h₂ hz hlo hhi hs ?_⟩
    exact hw.imp (fun h => ⟨h.1,h.2.trans (Nat.mul_le_mul_left 6 hB)⟩)
      (fun h => ⟨h.1,h.2.trans (Nat.mul_le_mul_left 16 hB)⟩)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsRawBreadthPairWindow.gWith_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsRawBreadthPairWindow.gWith_le
