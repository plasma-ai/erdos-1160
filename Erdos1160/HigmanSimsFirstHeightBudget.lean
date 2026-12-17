module

public import Erdos1160.HigmanSimsRawBreadthPairs
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsDecomposableNumerics

/-!
# Count the first two layers with arbitrary radix exponents
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- Total radix height strictly above the second ordinary layer. -/
def SimsOuterProfile.tailHeight (P : SimsOuterProfile m d c) : ℕ :=
  ∑ i ∈ Finset.Icc 3 c, P.height i

/-- Excess of the first ordinary layer over its generating rank. -/
def SimsOuterProfile.firstExcess (P : SimsOuterProfile m d c) : ℕ := P.height 1 - d

private theorem first_excess_split (hc : 3 ≤ c) :
    d + P.firstExcess + P.height 2 + P.tailHeight = m := by
  have hsum : (∑ i ∈ Finset.Icc 1 c, P.height i) = m := sum_simsRadixProfileHeight P.1 P.2.1
  rw [split_heights (by omega : 1 ≤ c), split_heights (by omega : 2 ≤ c)] at hsum
  have hd := layerSize_le_height P 1
  rw [P.2.1.property] at hd
  change P.height 1 + (P.height 2 + P.tailHeight) = m at hsum
  unfold SimsOuterProfile.firstExcess
  omega

private theorem power_within_le (i : ℕ) :
    (∑ j : Fin (P.layout.layerSize i), (P.layout.layerSize i-1-j.val)*(P.radixExponent i j-1)) ≤
      P.layout.layerSize i * (P.height i - P.layout.layerSize i) := by
  let k := P.layout.layerSize i
  have hsum : (∑ j, (P.radixExponent i j-1)) + k = P.height i := calc
    _ = (∑ j : Fin k, (P.radixExponent i j-1)) + ∑ _j : Fin k, 1 := by simp [k]
    _ = ∑ j : Fin k, (P.radixExponent i j-1+1) := Finset.sum_add_distrib.symm
    _ = _ := Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (P.1.one_le_blocksFun _)
  calc
    _ ≤ ∑ j : Fin k, k*(P.radixExponent i j-1) := Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_right _ (by change k-1-j.val ≤ k; omega)
    _ = _ := by rw [← Finset.mul_sum, show (∑ j, (P.radixExponent i j-1)) = P.height i-k by omega]

private theorem power_arbitrary_radix_le (hc : 3 ≤ c) :
    let r := P.layout.layerSize 2
    simsPowerArrayExponent P.layout P.radixExponent c ≤
      d*(m-d) + r*(P.tailHeight + (P.height 2-r)) + P.tailHeight^2 := by
  classical
  intro r
  let k := P.layout.layerSize
  let h := P.height
  let H := P.tailHeight
  let row (i : ℕ) := k i * (∑ j ∈ Finset.Ioc i c, h j) +
    ∑ j : Fin (k i), (k i-1-j.val)*(P.radixExponent i j-1)
  have ht : (∑ j ∈ Finset.Ioc 2 c, h j) = H := by
    rw [← Finset.Icc_add_one_left_eq_Ioc]
    rfl
  have htwo : (∑ j ∈ Finset.Ioc 1 c, h j) = h 2+H := by
    rw [← Finset.Icc_add_one_left_eq_Ioc]
    exact split_heights (h := h) (i := 2) (by omega : 2 ≤ c)
  have hsplit := first_excess_split (P := P) hc
  have hfirst : row 1 ≤ d*(m-d) := calc
    _ ≤ k 1*(h 2+H) + k 1*(h 1-k 1) := by
      dsimp only [row]; rw [htwo]; exact Nat.add_le_add_left (power_within_le (P := P) 1) _
    _ = _ := by
      rw [show k 1 = d from P.2.1.property, ← Nat.mul_add]
      congr 1
      change P.height 2 + P.tailHeight + P.firstExcess = m-d
      omega
  have hsecond : row 2 ≤ r*(H+(h 2-r)) := by
    dsimp only [row]; rw [ht, Nat.mul_add r]; exact Nat.add_le_add_left (power_within_le (P := P) 2) _
  have hhigher : (∑ i ∈ Finset.Icc 3 c, row i) ≤ H^2 := calc
    _ ≤ ∑ i ∈ Finset.Icc 3 c, h i*H := by
      apply Finset.sum_le_sum
      intro i hi
      have hk : k i ≤ h i := layerSize_le_height P i
      have htail : h i + (∑ j ∈ Finset.Ioc i c, h j) ≤ H := by
        rw [← Finset.Icc_add_one_left_eq_Ioc, ← split_heights (Finset.mem_Icc.mp hi).2]
        exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩)
      calc
        row i ≤ k i * (∑ j ∈ Finset.Ioc i c, h j) + k i*(h i-k i) :=
          Nat.add_le_add_left (power_within_le (P := P) i) _
        _ ≤ h i*H := by rw [← Nat.mul_add]; exact Nat.mul_le_mul hk (by omega)
    _ = _ := by
      rw [← Finset.sum_mul, sq]
      rfl
  change (∑ i ∈ Finset.Icc 1 c, row i) ≤ _
  rw [split_heights (by omega : 1 ≤ c), split_heights (by omega : 2 ≤ c)]
  change row 1 + (row 2 + ∑ i ∈ Finset.Icc 3 c, row i) ≤ _
  simpa only [Nat.add_assoc] using Nat.add_le_add hfirst (Nat.add_le_add hsecond hhigher)

namespace SimsOuterProfile.Witness

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

omit [Group.IsNilpotent G] in
include W in
/-- Each excess bit in the first layer removes a full first-pair row. The
second-rank pivot square and all actual breadth credits are retained. -/
theorem totalExponent_add_firstExcess_le (hc : 3 ≤ c) :
    let z := m-d
    let r := P.layout.layerSize 2
    let s := P.coreSize
    let D := d.choose 2
    let Q := (d-s).choose 2
    let H := P.tailHeight
    P.totalExponent + P.firstExcess*D + r^2 + Q*P.totalBreadth ≤
      z*D + d*z + s*(r*H+P.higherPairs) + H^2 := by
  classical
  intro z r s D Q H
  let A := D-r
  let I := Finset.Ico 2 c
  let F := Nat.card P.sites.Mixed
  let a := fun i : ℕ => if i=2 then F else s*P.layout.layerSize i
  let g := fun i : ℕ => if i=2 then a 2*P.height 3 else min (P.layout.layerSize i*(s*P.height (i+1)))
    (s*(P.breadth i*(P.height i+P.height (i+1)-P.breadth i+1)))
  let R := ∑ i ∈ I, (a i*(∑ j ∈ Finset.Icc (i+2) c, P.height j) + g i)
  have hsplit := first_excess_split (P := P) hc
  have htotal : (∑ i ∈ Finset.Icc 2 c, P.height i) = P.height 2+H :=
    split_heights (by omega : 2 ≤ c)
  have hB : P.totalBreadth ≤ P.height 2+H := by
    have hsub : (∑ i ∈ I, P.height i) ≤ P.height 2+H := by
      rw [← htotal]
      exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le⟩)
    apply le_trans _ hsub
    apply Finset.sum_le_sum
    intro i hi
    have hp : 0 < i := by have := (Finset.mem_Ico.mp hi).1; omega
    have h := (P.sites.breadth_spec W.chart.actual hp).1
    rw [W.breadth _ hp, W.radix] at h
    exact h
  have he := Nat.card_le_card_of_injective P.sites.secondSite P.sites.secondSite.injective
  simp only [Nat.card_fin, card_simsFirstPairWithCoreEndpoint, P.2.1.property] at he
  change r ≤ D-Q at he
  have hQD : Q ≤ D := Nat.choose_le_choose 2 (Nat.sub_le d s)
  have hQ : Q ≤ A := by dsimp only [A]; omega
  have hF : F ≤ s*r := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hR : R ≤ s*(r*H+P.higherPairs) := calc
    _ ≤ ∑ i ∈ I, s*(P.layout.layerSize i*(∑ j ∈ Finset.Ioc i c, P.height j)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hil := Finset.mem_Ico.mp hi
      have ha : a i ≤ s*P.layout.layerSize i := by
        by_cases heq : i=2
        · simpa only [heq,a,ite_true] using hF
        · simp [a,heq]
      have hg : g i ≤ s*P.layout.layerSize i*P.height (i+1) := by
        by_cases heq : i=2
        · subst i
          simpa only [g,a,ite_true,Nat.reduceAdd] using Nat.mul_le_mul_right (P.height 3) hF
        · simpa only [g,ite_eq_right heq,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
            (min_le_left (P.layout.layerSize i*(s*P.height (i+1)))
              (s*(P.breadth i*(P.height i+P.height (i+1)-P.breadth i+1))))
      calc
        _ ≤ (s*P.layout.layerSize i)*(∑ j ∈ Finset.Icc (i+2) c, P.height j) +
              (s*P.layout.layerSize i)*P.height (i+1) := Nat.add_le_add (Nat.mul_le_mul_right _ ha) hg
        _ = (s*P.layout.layerSize i)*(P.height (i+1) + ∑ j ∈ Finset.Icc (i+2) c, P.height j) := by ring
        _ = s*(P.layout.layerSize i*(∑ j ∈ Finset.Ioc i c, P.height j)) := by
          rw [← split_heights (i := i+1) (by omega), Finset.Icc_add_one_left_eq_Ioc, Nat.mul_assoc]
    _ = ∑ i ∈ Finset.Icc 2 c, s*(P.layout.layerSize i*(∑ j ∈ Finset.Ioc i c, P.height j)) := by
      dsimp only [I]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 2 ≤ c)]
      simp
    _ ≤ _ := by
      rw [← Finset.mul_sum, split_heights (i := 2) (by omega)]
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add
      · rw [← Finset.Icc_add_one_left_eq_Ioc]
        rfl
      · exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (layerSize_le_height P i)
  have hbr : P.sites.sharpRadixExponent P.radixExponent P.breadth c + Q*P.totalBreadth =
      A*(P.height 2+H)+R := by
    unfold SimsCurrentSites.sharpRadixExponent
    dsimp only
    rw [P.2.1.property, ← P.sites.card_mixed]
    change A*P.height 2+A*H+R-Q*P.totalBreadth+Q*P.totalBreadth = _
    rw [← Nat.mul_add, Nat.sub_add_cancel ((Nat.mul_le_mul hQ hB).trans (Nat.le_add_right _ _))]
  have hpower : simsPowerArrayExponent P.layout P.radixExponent c ≤
      d*z + r*(H+(P.height 2-r)) + H^2 := power_arbitrary_radix_le (P := P) hc
  have hz : z=P.firstExcess+P.height 2+H := by dsimp only [z,H]; omega
  have hA : A+r=D := Nat.sub_add_cancel (he.trans (Nat.sub_le _ _))
  have hr : r ≤ P.height 2 := layerSize_le_height P 2
  have heq : A*(P.height 2+H)+P.firstExcess*D+r^2+r*(H+(P.height 2-r))=z*D := by
    have h₂ := Nat.sub_add_cancel hr
    rw [hz, ← hA]
    nlinarith only [congrArg (fun n : ℕ => r*n) h₂]
  change simsPowerArrayExponent P.layout P.radixExponent c + _ + _ + _ + Q*P.totalBreadth ≤ _
  omega

end SimsOuterProfile.Witness

/-- The first-layer excess, second pivots and breadth pay for the entire
ordinary profile and the metadata reserve. All layer radices are allowed. -/
structure SimsFirstHeightWindow (P : SimsOuterProfile m d c) : Prop where
  cutoff : 3 ≤ c
  heightBound : 1024 ≤ m-d
  lower : 19*(m-d) ≤ 10*d
  upper : 10*d ≤ 21*(m-d)
  budget :
    let z := m-d
    let H := P.tailHeight
    let r := P.layout.layerSize 2
    P.coreSize*(r*H+P.higherPairs)+H^2+4*z^2 ≤
      P.firstExcess*d.choose 2+r^2+(d-P.coreSize).choose 2*P.totalBreadth

private theorem height_pair_bounds (hc : 3 ≤ c) :
    let z := m-d
    let r := P.layout.layerSize 2
    let H := P.tailHeight
    H^2 ≤ z^2 ∧ 2*(r*H+P.higherPairs) ≤ z^2 ∧ r*H+P.higherPairs ≤ z*H := by
  intro z r H
  have hsum := first_excess_split (P := P) hc
  have hr : r ≤ P.height 2 := layerSize_le_height P 2
  have hrH : r+H ≤ z := by dsimp only [H,z]; omega
  have hH : H ≤ z := by omega
  have hsq : (r+H)^2 ≤ z^2 := Nat.pow_le_pow_left hrH 2
  have hT := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (simsHigherHeightPairs_le_half P.height c)
  change P.higherPairs*2 ≤ H^2 at hT
  refine ⟨Nat.pow_le_pow_left hH 2, ?_, ?_⟩
  · nlinarith only [hsq,hT,Nat.zero_le (r^2)]
  · have h := Nat.mul_le_mul_right H hrH
    nlinarith only [h,hT,Nat.zero_le P.higherPairs]

private theorem choose_two_lower {d z : ℕ} (hz : 1024 ≤ z) (hlo : 19*z ≤ 10*d) :
    3*z^2 ≤ 2*d.choose 2 := by
  simpa using outsidePairs_lower (s := 0) hz hlo (by simp)

/-- Every depth is allowed when the core size is at most three times the
first excess minus ten. -/
theorem simsFirstHeightWindow_of_core (hc : 3 ≤ c) (hz : 1024 ≤ m-d)
    (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d)) (hs : P.coreSize+10 ≤ 3*P.firstExcess) :
    SimsFirstHeightWindow P := by
  refine ⟨hc,hz,hlo,hhi,?_⟩
  let z := m-d
  let H := P.tailHeight
  let r := P.layout.layerSize 2
  let K := r*H+P.higherPairs
  change P.coreSize*K+H^2+4*z^2 ≤ _
  obtain ⟨hH,hK,_⟩ := height_pair_bounds (P := P) hc
  have h₁ := Nat.mul_le_mul_left P.coreSize hK
  have h₂ := Nat.mul_le_mul_right (z^2) hs
  have h₃ := Nat.mul_le_mul_left P.firstExcess (choose_two_lower hz hlo)
  change H^2 ≤ z^2 at hH
  change P.coreSize*(2*K) ≤ P.coreSize*z^2 at h₁
  change P.firstExcess*(3*z^2) ≤ P.firstExcess*(2*d.choose 2) at h₃
  nlinarith only [hH,h₁,h₂,h₃,Nat.zero_le (r^2),Nat.zero_le ((d-P.coreSize).choose 2*P.totalBreadth)]

/-- Every core is allowed when the first excess pays for the higher
height and the fixed reserve. -/
theorem simsFirstHeightWindow_of_tail (hc : 3 ≤ c) (hz : 1024 ≤ m-d)
    (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d)) (hx : 7*P.tailHeight+17 ≤ 5*P.firstExcess) :
    SimsFirstHeightWindow P := by
  refine ⟨hc,hz,hlo,hhi,?_⟩
  let z := m-d
  let H := P.tailHeight
  let r := P.layout.layerSize 2
  let K := r*H+P.higherPairs
  change P.coreSize*K+H^2+4*z^2 ≤ _
  have hs : P.coreSize ≤ d := Nat.le_of_lt_succ P.2.2.1.isLt
  obtain ⟨hH,_,hK⟩ := height_pair_bounds (P := P) hc
  have h₁ : P.coreSize*K ≤ d*(z*H) := Nat.mul_le_mul hs hK
  have h₂ := Nat.mul_le_mul_right (z*H) hhi
  have h₃ := Nat.mul_le_mul_right (z^2) hx
  have h₄ := Nat.mul_le_mul_left P.firstExcess (choose_two_lower hz hlo)
  change H^2 ≤ z^2 at hH
  change 10*d*(z*H) ≤ 21*z*(z*H) at h₂
  change (7*H+17)*z^2 ≤ 5*P.firstExcess*z^2 at h₃
  change P.firstExcess*(3*z^2) ≤ P.firstExcess*(2*d.choose 2) at h₄
  nlinarith only [hH,h₁,h₂,h₃,h₄,Nat.zero_le (r^2),Nat.zero_le ((d-P.coreSize).choose 2*P.totalBreadth)]

/-- In the square-root core range, each first-layer excess bit combines
with the breadth of the occupied successors. -/
theorem simsFirstHeightWindow_of_excess_and_breadth {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hc : 3 ≤ c) (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d)
    (hhi : 10*d ≤ 21*(m-d)) (hs : 4*P.coreSize*(P.coreSize+1) ≤ m-d)
    (hpaid : 16 ≤ 6*P.firstExcess+5*P.totalBreadth) : SimsFirstHeightWindow P := by
  refine ⟨hc,hz,hlo,hhi,?_⟩
  let z := m-d
  let H := P.tailHeight
  let s := P.coreSize
  let B := P.totalBreadth
  let Q := (d-s).choose 2
  let r := P.layout.layerSize 2
  let K := r*H+P.higherPairs
  have hHB : H ≤ s*B := by
    have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 c) => W.successor_le_breadth hi)
    rw [← Finset.mul_sum, Finset.sum_Ico_add'] at hh
    simpa only [H,s,B,SimsOuterProfile.tailHeight,SimsOuterProfile.totalBreadth,Nat.reduceAdd,
      Finset.Ico_add_one_right_eq_Icc] using hh
  have hsum := first_excess_split (P := P) hc
  have hHz : H ≤ z := by dsimp only [H,z]; omega
  have hpair : K ≤ z*H := (height_pair_bounds (P := P) hc).2.2
  have hcost : 4*((s+1)*z*H) ≤ z^2*B := calc
    _ ≤ 4*((s+1)*z*(s*B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hHB)
    _ = (4*s*(s+1))*(z*B) := by ring
    _ ≤ z*(z*B) := Nat.mul_le_mul_right _ hs
    _ = _ := by ring
  have hK := Nat.mul_le_mul_left s hpair
  have hH := Nat.mul_le_mul_right H hHz
  have hQ := Nat.mul_le_mul_right B (outsidePairs_lower hz hlo hs)
  have hD := Nat.mul_le_mul_left P.firstExcess (choose_two_lower hz hlo)
  have hB := Nat.mul_le_mul_right (z^2) hpaid
  change s*K+H^2+4*z^2 ≤ P.firstExcess*d.choose 2+r^2+Q*B
  change 3*z^2*B ≤ 2*Q*B at hQ
  change P.firstExcess*(3*z^2) ≤ P.firstExcess*(2*d.choose 2) at hD
  change 16*z^2 ≤ (6*P.firstExcess+5*B)*z^2 at hB
  nlinarith only [hK,hH,hQ,hD,hB,hcost,Nat.zero_le (r^2)]

namespace SimsFirstHeightWindow

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (S : SimsFirstHeightWindow P) (W : P.Witness G)

omit [Group.IsNilpotent G] in
include S W in
theorem exponent_margin :
    (P.totalExponent : ℝ) + ((m-d : ℕ) : ℝ)^2/3 ≤ higmanExponent (m+1)-m-m := by
  let z := m-d
  have hz : 1024 ≤ z := S.heightBound
  have hlo : 19*z ≤ 10*d := S.lower
  have hhi : 10*d ≤ 21*z := S.upper
  have hm : m=d+z := by dsimp only [z] at *; omega
  have hsaved := S.budget
  have hc := W.totalExponent_add_firstExcess_le S.cutoff
  have hNat : P.totalExponent+4*z^2 ≤ z*d.choose 2+d*z := by
    dsimp only at hc hsaved
    dsimp only [z]
    omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hNat
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_choose_two] at hR
  have hupper : 10*(d:ℝ) ≤ 21*z := by exact_mod_cast hhi
  have hlarge : (1024:ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ) ≤ z := by positivity
  have hm₂ : ((d:ℝ)+z)^2 ≤ (31*(z:ℝ)/10)^2 := by
    rw [sq,sq]; apply mul_le_mul <;> linarith only [hupper,hz₀,Nat.cast_nonneg (α := ℝ) d]
  have hdz := mul_le_mul_of_nonneg_right hupper hz₀
  have hbig := mul_nonneg (sub_nonneg.mpr hlarge) hz₀
  have hcubic := mul_nonneg (sq_nonneg ((d:ℝ)-2*z)) (show 0 ≤ 4*(d:ℝ)+z by positivity)
  change (P.totalExponent:ℝ)+(z:ℝ)^2/3 ≤ _
  conv_rhs => rw [hm]
  unfold higmanExponent
  push_cast
  nlinarith only [hR,hm₂,hdz,hbig,hcubic,hlarge,hupper]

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

end SimsFirstHeightWindow

/-- A group with a counted first-height chart. -/
def HasSimsFirstHeightProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d c : ℕ) (P : SimsOuterProfile m d c), Nonempty (P.Witness G) ∧ c ≤ m ∧ SimsFirstHeightWindow P

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsFirstHeightWindow.gWith_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsFirstHeightWindow.gWith_le
