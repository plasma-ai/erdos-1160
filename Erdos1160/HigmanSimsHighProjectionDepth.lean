module

public import Erdos1160.HigmanSimsCommonFirstDepthUnion
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsTerminalMixedWindow
import all Erdos1160.HigmanSimsDoubleFourth

/-!
# Higher-rank scalar projections at arbitrary ordinary cutoff
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- The rank-two Jacobi saving pays for mixed and higher rows at any cutoff
when their aggregate cost fits the quadratic allowance. -/
structure SimsHighProjectionDepthWindow (P : SimsOuterProfile m d c) : Prop where
  cutoff : 3 ≤ c
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  thirdLower : 2 ≤ P.layout.layerSize 3
  heightBound : 1024 ≤ m - d
  lower : 19 * (m - d) ≤ 10 * d
  upper : 10 * d ≤ 21 * (m - d)
  continuation :
    let z := m - d
    let r := P.layout.layerSize 2
    let H := z - r
    4 * (r * H + (H - 1) * Nat.card P.sites.Mixed + (P.coreSize + 1) * P.higherPairs) ≤
      4 * ((z + 8) * r) + z ^ 2

private theorem thirdRank_le_higherHeight {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    P.layout.layerSize 3 ≤ m - d - P.layout.layerSize 2 := by
  have h := P.sum_height_ge_three h₁ h₂
  rw [split_heights hc, SimsOuterProfile.Witness.height_eq_size
    (W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl)] at h
  change P.layout.layerSize 3 + (∑ j ∈ Finset.Icc 4 c, P.height j) = m-d-P.layout.layerSize 2 at h
  omega

/-- The profile criterion holds uniformly when the full higher height is at most
one ninth of the order complement and the core pays for its mixed rows. -/
theorem simsHighProjectionDepthWindow_of_core {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3)
    (hz : 1024 ≤ m - d) (hlo : 19 * (m - d) ≤ 10 * d) (hhi : 10 * d ≤ 21 * (m - d))
    (hs : (m - d - P.layout.layerSize 2 - 1) * P.coreSize ≤ m - d + 8)
    (hdepth : 9 * (m - d - P.layout.layerSize 2) ≤ m - d) : SimsHighProjectionDepthWindow P := by
  refine ⟨hc, h₁, h₂, ht, hz, hlo, hhi, ?_⟩
  let z := m - d
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let s := P.coreSize
  let H := z - r
  let F := Nat.card P.sites.Mixed
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hzr : r + H = z := by dsimp only [H]; omega
  have htH : t ≤ H := thirdRank_le_higherHeight W hc h₁ h₂
  have ht' : 2 ≤ t := ht
  have hT : P.higherPairs ≤ H*(H-t) :=
    higherPairs_le_height_tail h₁ h₂ (W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl) hc
  have hF : F ≤ s*r := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hs' : (H-1)*s ≤ z+8 := hs
  have hmix : (H-1)*F ≤ (z+8)*r := calc
    _ ≤ (H-1)*(s*r) := Nat.mul_le_mul_left _ hF
    _ = ((H-1)*s)*r := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hs'
  have hrow : (s+1)*(H-t) ≤ z+8+H := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm s]
    have hsub : H-t ≤ H-1 := by omega
    have hs0 := Nat.mul_le_mul_right s hsub
    omega
  have hrest : r*H + (s+1)*P.higherPairs ≤ (2*z+8)*H := calc
    _ ≤ r*H + (s+1)*(H*(H-t)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hT) _
    _ = r*H+((s+1)*(H-t))*H := by ring
    _ ≤ r*H+(z+8+H)*H := Nat.add_le_add_left (Nat.mul_le_mul_right _ hrow) _
    _ = (2*z+8)*H := by rw [← Nat.add_mul]; congr 1; omega
  have h9 : 9*H ≤ z := hdepth
  have hz' : 1024 ≤ z := hz
  have hcost : 4*((2*z+8)*H) ≤ z^2 := calc
    _ = (8*z+32)*H := by ring
    _ ≤ (9*z)*H := Nat.mul_le_mul_right _ (by omega)
    _ = z*(9*H) := by ring
    _ ≤ z*z := Nat.mul_le_mul_left _ h9
    _ = _ := (sq z).symm
  change 4 * (r*H+(H-1)*F+(s+1)*P.higherPairs) ≤ 4*((z+8)*r)+z^2
  omega

/-- Both kinds of mixed action fit their allowances whenever the core and
one more row use at most the order complement across all higher heights. -/
theorem simsMixedDepthWindows_of_core_height {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hs : (P.coreSize+1)*(m-d-P.layout.layerSize 2) ≤ m-d)
    (hh : 2*(m-d-P.layout.layerSize 2) ≤ m-d) :
    SimsCommonFirstDepthWindow P ∧ SimsHighProjectionDepthWindow P := by
  let z := m-d
  let r := P.layout.layerSize 2
  let H := z-r
  let t := P.layout.layerSize 3
  let s := P.coreSize
  let F := Nat.card P.sites.Mixed
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hzr : r+H = z := by dsimp only [H]; omega
  have htH : t ≤ H := thirdRank_le_higherHeight W hc h₁ h₂
  have hhalf : 2*H ≤ z := hh
  have hsH : (s+1)*H ≤ z := hs
  have hsr : s*H ≤ r := by rw [Nat.add_mul, one_mul] at hsH; omega
  have hF : F ≤ s*r := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hT : P.higherPairs * 2 ≤ H^2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp
    simpa only [SimsOuterProfile.higherPairs, P.sum_height_ge_three h₁ h₂] using simsHigherHeightPairs_le_half P.height c
  have hrows : 4*((s+1)*P.higherPairs) ≤ z^2 := by
    have hbound := Nat.mul_le_mul hsH hhalf
    have hpairs := Nat.mul_le_mul_left (s+1) hT
    nlinarith only [hbound, hpairs]
  have hsub : s*(H-t) ≤ r-t := by
    by_cases hs0 : s=0
    · simp [hs0]
    have hst : t ≤ s*t := by simpa only [one_mul] using Nat.mul_le_mul_right t (by omega : 1 ≤ s)
    have he : s*(H-t)+s*t = s*H := by rw [← Nat.mul_add, Nat.sub_add_cancel htH]
    omega
  have hlow : F*(H-t) ≤ r*(r-t) := calc
    _ ≤ (s*r)*(H-t) := Nat.mul_le_mul_right _ hF
    _ = r*(s*(H-t)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hsub
  have hhigh : r*H + (H-1)*F ≤ (z+8)*r := calc
    _ ≤ r*H+H*(s*r) := Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) hF) _
    _ = ((s+1)*H)*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  constructor
  · refine ⟨hc,h₁,h₂,ht,hz,hlo,hhi,?_⟩
    change 4*((s+1)*P.higherPairs+F*(H-t)) ≤ 4*((t-2)*d.choose 2+r*(r-t))+z^2
    omega
  · refine ⟨hc,h₁,h₂,ht,hz,hlo,hhi,?_⟩
    change 4*(r*H+(H-1)*F+(s+1)*P.higherPairs) ≤ 4*((z+8)*r)+z^2
    omega

namespace SimsHighProjectionDepthWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsHighProjectionDepthWindow P) (W : P.Witness G)

include S W in
theorem exponent_margin {a : ℕ} (ha : 2 ≤ a) (har : a ≤ P.layout.layerSize 2) :
    let E := simsPowerArrayExponent P.layout P.radixExponent c +
      ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed + W.jacobiBracketExponent a)
    (E : ℝ) + ((m - d : ℕ) : ℝ) ^ 2 / 3 ≤ higmanExponent (m + 1) - m - m := by
  intro E
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let z := m - d
  let H := z-r
  let F := Nat.card P.sites.Mixed
  let K := r*H + (H-1)*F + (P.coreSize+1)*P.higherPairs
  have hz : 1024 ≤ z := S.heightBound
  have hlo : 19*z ≤ 10*d := S.lower
  have hhi : 10*d ≤ 21*z := S.upper
  have hm : m = d+z := by dsimp only [z] at *; omega
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement S.cutoff S.binaryFirst S.binarySecond
  have hzr : z = r+H := by dsimp only [H]; omega
  have htH : t ≤ H := thirdRank_le_higherHeight W S.cutoff S.binaryFirst S.binarySecond
  have ht : 2 ≤ t := S.thirdLower
  obtain ⟨hg, hrD, _⟩ := SimsTerminalProjectionWindow.choose_bounds hz hlo hhi hrz
  have hfirst := SimsDoubleFourthShape.firstTable_le_two_charge (r := r) ha har (by omega) hrD hg
  have hpower := W.commonFirst_power_eq S.cutoff S.binaryFirst S.binarySecond
  have htail := W.commonFirst_continuation_le S.binaryFirst S.binarySecond
  have hmix : (t-1)*F + F*(H-t) = (H-1)*F := by
    rw [Nat.mul_comm F, ← Nat.add_mul]
    congr 1
    omega
  have hcap : E + (d-1).choose 2 + (d-2).choose 2 ≤
      z*(d.choose 2-r)+d*z+K+2*(d+2*r) := by
    dsimp only [E, SimsOuterProfile.Witness.jacobiBracketExponent]
    rw [P.2.1.property, hpower]
    have htail' : P.sites.higherLeadingCost P.radixExponent +
        (∑ j ∈ Finset.range (c-2), P.sites.positiveExcessCost W.chart.actual (j+1)) ≤
        H*(d.choose 2-r)+F*(H-t)+P.coreSize*P.higherPairs := htail
    have hsplit : z*(d.choose 2-r) = r*(d.choose 2-r)+H*(d.choose 2-r) := by rw [hzr, Nat.add_mul]
    dsimp only [K]
    rw [hsplit, Nat.add_mul P.coreSize, one_mul]
    change d*z+r*H+P.higherPairs+((t-1)*F+(simsJacobiFirstTableExponent d r a+_))+_+_ ≤ _
    omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hcap
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrD,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_choose_two] at hR
  have hK : 4*K ≤ 4*((z+8)*r)+z^2 := S.continuation
  have hK' := (Nat.cast_le (α := ℝ)).mpr hK
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hK'
  have hh := SimsTerminalProjectionWindow.numeric_margin hz hlo hhi hzr (E := E)
    (by nlinarith only [hR, hK'])
  change (E : ℝ) + (z : ℝ) ^ 2 / 3 ≤ _
  conv_rhs => rw [hm]
  simpa only [Nat.cast_add] using hh

include S in
/-- The entire high-projection union leaves one term in the per-profile allowance
for a separately bounded common-first branch. -/
theorem gWith_le :
    (gWith (fun G => ∃ W : P.Witness G, W.HasHighMixedProjection) (2^m) : ℝ) ≤
      (((m+1)^3-1 : ℕ) : ℝ) * 2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  classical
  let T := {G : FiniteGrp.{0} | Nat.card G = 2^m ∧ ∃ W : P.Witness G, W.HasHighMixedProjection}
  by_cases hn : T.Nonempty
  case neg =>
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    unfold gWith
    change ((Quotient.mk _ '' T).ncard : ℝ) ≤ _
    rw [he, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨G, hG, V, _⟩ := hn
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let r := P.layout.layerSize 2
  let t := P.layout.layerSize 3
  let power := simsPowerArrayExponent P.layout P.radixExponent c
  let E (a : ℕ) := power + ((t-1)*Nat.card P.sites.Mixed+V.jacobiBracketExponent a)
  let I := Finset.Icc 2 (min d r)
  let B := higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3
  have hc := (Nat.cast_le (α := ℝ)).mpr (gWith_simsHighMixedProjectionOuterProfile_le V S.binarySecond)
  change _ ≤ (((t+t.choose 2) * ∑ a ∈ I, 2 ^ E a : ℕ) : ℝ) at hc
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hc
  have hhigh (a) (ha : a ∈ I) : (2 : ℝ)^(E a) ≤ 2^B := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact le_sub_iff_add_le.mpr (S.exponent_margin V (Finset.mem_Icc.mp ha).1
      ((Finset.mem_Icc.mp ha).2.trans (min_le_right _ _)))
  have hsum := Finset.sum_le_sum hhigh
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have htm : t ≤ m := (thirdRank_le_higherHeight V S.cutoff S.binaryFirst S.binarySecond).trans
    ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hd : d ≤ m := by have := S.heightBound; omega
  have hcard : I.card ≤ m := by
    dsimp only [I]
    rw [Nat.card_Icc]
    have := min_le_left d r
    omega
  have hchoices : (t+t.choose 2)*I.card ≤ (m+1)^3-1 := by
    have h := (Nat.choose_le_pow t 2).trans (Nat.pow_le_pow_left htm 2)
    have h' := Nat.mul_le_mul (Nat.add_le_add htm h) hcard
    have hh : (t+t.choose 2)*I.card+1 ≤ (m+1)^3 := by nlinarith only [h']
    omega
  have hchoices' := (Nat.cast_le (α := ℝ)).mpr hchoices
  push_cast only [Nat.cast_add, Nat.cast_mul] at hchoices'
  calc
    _ ≤ ((t : ℝ)+t.choose 2) * ∑ a ∈ I, (2 : ℝ)^(E a) := hc
    _ ≤ ((t : ℝ)+t.choose 2) * (I.card*(2 : ℝ)^B) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (((t : ℝ)+t.choose 2)*I.card)*(2 : ℝ)^B := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hchoices' (by positivity)

end SimsHighProjectionDepthWindow

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsHighProjectionDepthWindow.gWith_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsHighProjectionDepthWindow.gWith_le
