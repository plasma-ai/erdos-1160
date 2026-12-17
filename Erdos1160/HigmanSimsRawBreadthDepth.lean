module

public import Erdos1160.HigmanSimsHighProjectionDepthUnion
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsTerminalMixedWindow

/-!
# Use the summed breadth of an ordinary Sims profile at arbitrary depth
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- Only weights with a possible successor contribute a breadth credit. -/
def SimsOuterProfile.totalBreadth (P : SimsOuterProfile m d c) : ℕ := ∑ i ∈ Finset.Ico 2 c, P.breadth i

/-- Number of successor layers of positive height at weights three and above. -/
def SimsOuterProfile.occupiedSuccessors (P : SimsOuterProfile m d c) : ℕ :=
  ∑ i ∈ Finset.Ico 2 c, if 0 < P.height (i+1) then 1 else 0

namespace SimsOuterProfile.Witness

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

include W in
private theorem successor_le_breadth {i : ℕ} (hi : i ∈ Finset.Ico 2 c) :
    P.height (i+1) ≤ P.coreSize * P.breadth i := by
  let U : SimsCurrentWitness P.sites W.chart 1 :=
    { carrier := G
      chart := W.chart
      prior := ⟨fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
      boundedPower := W.boundedPower
      bounded := fun p q _ => W.boundedBracket p q
      second := W.second
      third := W.third }
  have hp : 0 < i := by have := (Finset.mem_Ico.mp hi).1; omega
  have h := U.successorHeight_le hp
  rw [W.radix, W.breadth i hp] at h
  exact h

include W in
theorem occupiedSuccessors_le_totalBreadth : P.occupiedSuccessors ≤ P.totalBreadth := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hh : 0 < P.height (i+1)
  · rw [ite_eq_left hh]
    have h := W.successor_le_breadth hi
    by_contra! he
    have hz : P.breadth i=0 := by omega
    rw [hz,mul_zero] at h
    omega
  · simp [hh]

include W in
theorem higherHeight_le_core_mul_totalBreadth (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) : m-d-P.layout.layerSize 2 ≤ P.coreSize * P.totalBreadth := by
  have hrow (i : ℕ) (hi : i ∈ Finset.Ico 2 c) : P.height (i+1) ≤ P.coreSize * P.breadth i :=
    W.successor_le_breadth hi
  have h := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum, Finset.sum_Ico_add'] at h
  rw [← P.sum_height_ge_three h₁ h₂]
  simpa only [Nat.reduceAdd, Finset.Ico_add_one_right_eq_Icc, SimsOuterProfile.totalBreadth] using h

include W in
/-- The full power array and sharp bracket exponent together still retain
the breadth credit on each first pair outside the core. -/
theorem totalExponent_add_breadth_le_pairs (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let z := m-d
    let r := P.layout.layerSize 2
    let s := P.coreSize
    let H := z-r
    P.totalExponent + (d-s).choose 2 * P.totalBreadth ≤
      z*(d.choose 2-r) + d*z + (s+1)*(r*H+P.higherPairs) := by
  classical
  intro z r s H
  let A := d.choose 2-r
  let Q := (d-s).choose 2
  let I := Finset.Ico 2 c
  let F := Nat.card P.sites.Mixed
  let a := fun i : ℕ => if i=2 then F else s*P.layout.layerSize i
  let g := fun i : ℕ => if i=2 then a 2*P.height 3 else min (P.layout.layerSize i*(s*P.height (i+1)))
    (s*(P.breadth i*(P.height i+P.height (i+1)-P.breadth i+1)))
  let R := ∑ i ∈ I, (a i*(∑ j ∈ Finset.Icc (i+2) c, P.height j) + g i)
  have hrz : r ≤ z := secondRank_le_orderComplement hc h₁ h₂
  have hzr : r+H=z := by dsimp only [H]; omega
  have h₂' : P.height 2=r := height_eq_size h₂
  have hH : (∑ i ∈ Finset.Icc 3 c, P.height i) = H := P.sum_height_ge_three h₁ h₂
  have htotal : (∑ i ∈ Finset.Icc 2 c, P.height i) = z := by
    rw [split_heights (by omega : 2 ≤ c), h₂', show 2+1=3 by decide, hH, hzr]
  have hsum : (∑ i ∈ I, P.height i) ≤ z := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le⟩)
  have hB : P.totalBreadth ≤ z := by
    apply le_trans _ hsum
    apply Finset.sum_le_sum
    intro i hi
    have hp : 0 < i := by have := (Finset.mem_Ico.mp hi).1; omega
    have h := (P.sites.breadth_spec W.chart.actual hp).1
    rw [W.breadth _ hp, W.radix] at h
    exact h
  have hQ : Q ≤ A := by
    have he := Nat.card_le_card_of_injective P.sites.secondSite P.sites.secondSite.injective
    simp only [Nat.card_fin, card_simsFirstPairWithCoreEndpoint, P.2.1.property] at he
    have hb := Nat.choose_le_choose 2 (Nat.sub_le d s)
    change Q ≤ d.choose 2-r
    change r ≤ d.choose 2-Q at he
    dsimp only [Q] at *
    omega
  have hF : F ≤ s*r := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hR : R ≤ s*(r*H+P.higherPairs) := calc
    _ ≤ ∑ i ∈ I, s*(P.height i*(∑ j ∈ Finset.Ioc i c, P.height j)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hil := Finset.mem_Ico.mp hi
      have hb : P.height i = P.layout.layerSize i := height_eq_size (W.binary_all h₁ h₂ i (by omega))
      have ha : a i ≤ s*P.height i := by
        by_cases he : i=2
        · simpa only [he,a,ite_true,h₂'] using hF
        · simp [a,he,hb]
      have hg : g i ≤ s*P.height i*P.height (i+1) := by
        by_cases he : i=2
        · subst i
          simpa only [g,a,ite_true,h₂',Nat.reduceAdd] using Nat.mul_le_mul_right (P.height 3) hF
        · simpa only [g,ite_eq_right he,hb,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
            (min_le_left (P.layout.layerSize i*(s*P.height (i+1)))
              (s*(P.breadth i*(P.height i+P.height (i+1)-P.breadth i+1))))
      calc
        _ ≤ (s*P.height i)*(∑ j ∈ Finset.Icc (i+2) c, P.height j) + (s*P.height i)*P.height (i+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ha) hg
        _ = (s*P.height i)*(P.height (i+1) + ∑ j ∈ Finset.Icc (i+2) c, P.height j) := by ring
        _ = s*(P.height i*(∑ j ∈ Finset.Ioc i c, P.height j)) := by
          rw [← split_heights (i := i+1) (by omega), Finset.Icc_add_one_left_eq_Ioc, Nat.mul_assoc]
    _ = ∑ i ∈ Finset.Icc 2 c, s*(P.height i*(∑ j ∈ Finset.Ioc i c, P.height j)) := by
      dsimp only [I]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 2 ≤ c)]
      simp
    _ = s*(r*H+P.higherPairs) := by
      rw [← Finset.mul_sum, split_heights (i := 2) (by omega), h₂', ← Finset.Icc_add_one_left_eq_Ioc]
      change s*(r*(∑ j ∈ Finset.Icc 3 c, P.height j)+P.higherPairs) = _
      rw [hH]
  have hbr : P.sites.sharpRadixExponent P.radixExponent P.breadth c = A*z+R-Q*P.totalBreadth := by
    unfold SimsCurrentSites.sharpRadixExponent
    dsimp only
    rw [P.2.1.property, ← P.sites.card_mixed]
    change A*P.height 2 + A*(∑ i ∈ Finset.Icc 3 c, P.height i)+R-Q*P.totalBreadth = _
    rw [h₂',hH,← Nat.mul_add,hzr]
  have hbr' : P.sites.sharpRadixExponent P.radixExponent P.breadth c + Q*P.totalBreadth = A*z+R := by
    rw [hbr, Nat.sub_add_cancel ((Nat.mul_le_mul hQ hB).trans (Nat.le_add_right _ _))]
  have hpower : simsPowerArrayExponent P.layout P.radixExponent c = d*z+r*H+P.higherPairs :=
    W.commonFirst_power_eq hc h₁ h₂
  change simsPowerArrayExponent P.layout P.radixExponent c + _ + Q*P.totalBreadth ≤ z*A+d*z+(s+1)*(r*H+P.higherPairs)
  rw [Nat.add_assoc, hbr', hpower, Nat.add_mul s, one_mul, Nat.mul_comm z A]
  omega

include W in
/-- Bounding the strict pair sum by half the square of the higher height gives
the uniform order-complement bound. -/
theorem totalExponent_add_breadth_le (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let z := m-d
    let r := P.layout.layerSize 2
    let s := P.coreSize
    let H := z-r
    P.totalExponent + (d-s).choose 2 * P.totalBreadth ≤
      z*(d.choose 2-r) + d*z + (s+1)*z*H := by
  intro z r s H
  have hrz : r ≤ z := secondRank_le_orderComplement hc h₁ h₂
  have hzr : r+H=z := by dsimp only [H]; omega
  have hT := simsHigherHeightPairs_le_half P.height c
  rw [P.sum_height_ge_three h₁ h₂] at hT
  have hp : r*H+P.higherPairs ≤ z*H := by
    rw [← hzr,Nat.add_mul,← sq]
    exact Nat.add_le_add_left (hT.trans (Nat.div_le_self _ _)) _
  have h := W.totalExponent_add_breadth_le_pairs hc h₁ h₂
  exact h.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (s+1) hp) _)

end SimsOuterProfile.Witness

/-- The full first-pair breadth credit pays for the higher rows and the common
quadratic reserve at arbitrary depth. -/
structure SimsRawBreadthDepthWindow (P : SimsOuterProfile m d c) : Prop where
  cutoff : 3 ≤ c
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  heightBound : 1024 ≤ m-d
  lower : 19*(m-d) ≤ 10*d
  upper : 10*d ≤ 21*(m-d)
  budget :
    let z := m-d
    let H := z-P.layout.layerSize 2
    (P.coreSize+1)*z*H+5*z^2 ≤ (d-P.coreSize).choose 2*P.totalBreadth

private theorem outsidePairs_lower {d z s : ℕ} (hz : 1024 ≤ z) (hlo : 19*z ≤ 10*d)
    (hs : 4*s*(s+1) ≤ z) : 3*z^2 ≤ 2*(d-s).choose 2 := by
  have hs16 : 16*s ≤ z := by
    by_cases h : 16 ≤ s+1
    · have he := Nat.mul_le_mul_left (4*s) h
      omega
    · omega
  have hsd : s ≤ d := by omega
  have hd' : 7*(z:ℝ) ≤ 4*(d-(s:ℝ)) := by
    have h : 7*(z:ℝ)+4*s ≤ 4*d := by exact_mod_cast (show 7*z+4*s ≤ 4*d by omega)
    linarith only [h]
  have hpos : 0 ≤ (d:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hsd)
  have hz' : (1024:ℝ) ≤ z := by exact_mod_cast hz
  have hprod : (7*(z:ℝ)/4)*(7*z/4-1) ≤ (d-(s:ℝ))*(d-s-1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hpos
  have h : 3*(z:ℝ)^2 ≤ 2*((d-s).choose 2 : ℕ) := by
    rw [Nat.cast_choose_two, Nat.cast_sub hsd]
    nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ (z:ℝ) by positivity)]
  exact_mod_cast h

/-- Four units of breadth suffice in the square-root core range. -/
theorem simsRawBreadthDepthWindow_of_smallCore {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d)
    (hhi : 10*d ≤ 21*(m-d)) (hcore : 4*P.coreSize*(P.coreSize+1) ≤ m-d)
    (hbreadth : 4 ≤ P.totalBreadth) : SimsRawBreadthDepthWindow P := by
  refine ⟨hc,h₁,h₂,hz,hlo,hhi,?_⟩
  let z := m-d
  let H := z-P.layout.layerSize 2
  let s := P.coreSize
  let B := P.totalBreadth
  let Q := (d-s).choose 2
  have hs : 4*s*(s+1) ≤ z := hcore
  have hB : 4 ≤ B := hbreadth
  have hH : H ≤ s*B := W.higherHeight_le_core_mul_totalBreadth h₁ h₂
  have hQ : 3*z^2 ≤ 2*Q := outsidePairs_lower hz hlo hs
  have hcost : 4*((s+1)*z*H) ≤ z^2*B := calc
    _ ≤ 4*((s+1)*z*(s*B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH)
    _ = (4*s*(s+1))*(z*B) := by ring
    _ ≤ z*(z*B) := Nat.mul_le_mul_right _ hs
    _ = _ := by ring
  have hsaved : (s+1)*z*H+5*z^2 ≤ Q*B := by
    have hq := Nat.mul_le_mul_right B hQ
    have hb := Nat.mul_le_mul_left (z^2) hB
    nlinarith only [hq,hb,hcost]
  exact hsaved

/-- At least three breadth units per four higher marks suffice for every small
least-core size once the total higher height reaches 32. -/
theorem simsRawBreadthDepthWindow_of_breadth (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d)
    (hhi : 10*d ≤ 21*(m-d)) (hs : 2*P.coreSize ≤ m-d+8)
    (hlong : 32 ≤ m-d-P.layout.layerSize 2)
    (hB : 3*(m-d-P.layout.layerSize 2) ≤ 4*P.totalBreadth) : SimsRawBreadthDepthWindow P := by
  refine ⟨hc,h₁,h₂,hz,hlo,hhi,?_⟩
  let z := m-d
  let H := z-P.layout.layerSize 2
  let s := P.coreSize
  let B := P.totalBreadth
  let Q := (d-s).choose 2
  have hz' : 1024 ≤ z := hz
  have hlo' : 19*z ≤ 10*d := hlo
  have hs' : 2*s ≤ z+8 := hs
  have hsd : s ≤ d := by omega
  have hq : 9*z^2 ≤ 10*Q := by
    have hA : 11*(z:ℝ) ≤ 8*(d-(s:ℝ)) := by
      have h : 11*(z:ℝ)+8*s ≤ 8*d := by exact_mod_cast (show 11*z+8*s ≤ 8*d by omega)
      linarith only [h]
    have hr : (1024:ℝ) ≤ z := by exact_mod_cast hz'
    have hpos : 0 ≤ (d:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hsd)
    have hp : (11*(z:ℝ)/8)*(11*z/8-1) ≤ (d-(s:ℝ))*(d-s-1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hpos
    have h : 9*(z:ℝ)^2 ≤ 10*((d-s).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub hsd]
      nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (z:ℝ) by positivity)]
    exact_mod_cast h
  have hBB : 3*H ≤ 4*B := hB
  have hcore : 100*(s+1) ≤ 51*z := by omega
  have hck := Nat.mul_le_mul_right (z*H) hcore
  have hqb := Nat.mul_le_mul hq hBB
  have hres := Nat.mul_le_mul_left (z^2) (show 32 ≤ H from hlong)
  change (s+1)*z*H+5*z^2 ≤ Q*B
  nlinarith only [hck,hqb,hres]

namespace SimsRawBreadthDepthWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsRawBreadthDepthWindow P) (W : P.Witness G)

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
  have hsaved : (s+1)*z*H+5*z^2 ≤ Q*B := S.budget
  have hc : P.totalExponent+Q*B ≤ z*(d.choose 2-r)+d*z+(s+1)*z*H :=
    W.totalExponent_add_breadth_le S.cutoff S.binaryFirst S.binarySecond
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

end SimsRawBreadthDepthWindow

/-- A profile admitted by the entire sharp exponent before splitting on the third-layer action. -/
def HasSimsRawBreadthDepth (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d c : ℕ) (P : SimsOuterProfile m d c) (_W : P.Witness G), c ≤ m ∧ SimsRawBreadthDepthWindow P

/-- All depths are counted at third rank at least two in the small-core range. -/
theorem rawBreadth_or_mixedDepth_of_core {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hc : 3 ≤ c) (hcm : c ≤ m) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : 2 ≤ P.layout.layerSize 3)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hs : 4*P.coreSize*(P.coreSize+1) ≤ m-d) :
    HasSimsRawBreadthDepth m G ∨ HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G := by
  by_cases hB : 4 ≤ P.totalBreadth
  · exact Or.inl ⟨d,c,P,W,hcm,simsRawBreadthDepthWindow_of_smallCore W hc h₁ h₂ hz hlo hhi hs hB⟩
  have h := W.higherHeight_le_core_mul_totalBreadth h₁ h₂
  let H := m-d-P.layout.layerSize 2
  let s := P.coreSize
  have hH : H ≤ s*3 := h.trans (Nat.mul_le_mul_left _ (by omega))
  have hlong : (s+1)*H ≤ m-d := calc
    _ ≤ (s+1)*(s*3) := Nat.mul_le_mul_left _ hH
    _ ≤ 4*s*(s+1) := by nlinarith only [Nat.zero_le (s*(s+1))]
    _ ≤ _ := hs
  have hhalf : 2*H ≤ m-d := by
    by_cases hs0 : s=0
    · rw [hs0,zero_mul] at hH; omega
    · exact (Nat.mul_le_mul_right H (by omega : 2 ≤ s+1)).trans hlong
  exact Or.inr (mixedDepth_cover_of_core_height W hc hcm h₁ h₂ ht hz hlo hhi hlong hhalf)

/-- Visible layer occupancy supplies the breadth test for all intrinsic core
sizes. This includes a third layer of rank two followed by positive unit layers
once the higher height reaches 32. -/
theorem rawBreadth_or_largeLeastCore_of_occupied {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (B : SimsPrescribedFirstSecond G) (hcore : P.coreSize = B.flag.length) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hlong : 32 ≤ m-d-P.layout.layerSize 2)
    (hocc : 3*(m-d-P.layout.layerSize 2) ≤ 4*P.occupiedSuccessors) :
    HasSimsRawBreadthDepth m G ∨ HasSimsLargeLeastCoreProfile m G := by
  by_cases hs : 2*P.coreSize ≤ m-d+8
  · exact Or.inl ⟨d,c,P,W,hcm,simsRawBreadthDepthWindow_of_breadth hc h₁ h₂ hz hlo hhi hs hlong
      (hocc.trans (Nat.mul_le_mul_left 4 W.occupiedSuccessors_le_totalBreadth))⟩
  · have hr := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
    have hlarge : SimsLargeLeastCoreShape P := ⟨by omega,h₁,h₂,by omega,by omega⟩
    exact Or.inr ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,B,hlarge,hcore⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsRawBreadthDepthWindow.gWith_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsRawBreadthDepthWindow.gWith_le
