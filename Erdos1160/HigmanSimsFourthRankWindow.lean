module

public import Erdos1160.HigmanSimsScalarRankFourth
public import Erdos1160.HigmanSimsHighProjectionDepth
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsRawBreadthPairs
import all Erdos1160.HigmanSimsShallowJacobiChart
import all Erdos1160.HigmanSimsTerminalMixedWindow

/-!
# A fourth ordinary height that pays for its continuation
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

/-- Each of the first k scalar rank increments saves at least the last
increment, and subsequent increments pay for their own rank metadata. -/
private theorem firstTable_le_fourth_charge {d r a k : ℕ} (hk : k ≤ a) (ha : a ≤ r)
    (hrd : r ≤ d) (hr : r ≤ d.choose 2) (hgap : d+2*r ≤ (d-r).choose 2) :
    simsJacobiFirstTableExponent d r a + k*(d-k).choose 2 ≤ r*(d.choose 2-r)+k*(d+2*r) := by
  have split (i : ℕ) (hi : i < d) :
      (d-i).choose 3 = (d-(i+1)).choose 2 + (d-(i+1)).choose 3 :=
    (congrArg (fun n : ℕ => n.choose 3) (show d-i=d-(i+1)+1 by omega)).trans (Nat.choose_succ_succ' _ 2)
  have hbase (n : ℕ) (hn : n ≤ k) : (d-n).choose 3+n*(d-k).choose 2 ≤ d.choose 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by omega)
      rw [split n (by omega)] at h
      have hs := Nat.choose_le_choose 2 (by omega : d-k ≤ d-(n+1))
      rw [Nat.succ_mul]
      omega
  have hstep : (d-a).choose 3+a*(d+2*r)+k*(d-k).choose 2 ≤ d.choose 3+k*(d+2*r) := by
    induction a, hk using Nat.le_induction with
    | base => have := hbase k le_rfl; omega
    | succ a _ ih =>
      have h := ih (by omega)
      rw [split a (by omega)] at h
      have hs := hgap.trans (Nat.choose_le_choose 2 (by omega : d-r ≤ d-(a+1)))
      rw [Nat.succ_mul]
      omega
  have ht := SimsShallowJacobiShape.firstTable_add_triples_le ha (ha.trans hrd) hr
  have he : a*(d+2*r)=a*(d+r)+a*r := by ring
  omega

private theorem fourth_continuation_budget {z d r H k s T F : ℕ}
    (hz : 1024 ≤ z) (hlo : 19*z ≤ 10*d) (hhi : 10*d ≤ 21*z) (hzr : r+H=z)
    (hk : 3 ≤ k) (hkH : k ≤ H) (hH : H ≤ 2*k) (hshort : 32*H ≤ z)
    (hs : s ≤ z) (hF : F ≤ s*r) (hT : 2*T ≤ H^2) (hmix : 8*((H-1)*s) ≤ 5*(k*z)) :
    r*H+F*(H-1)+(s+1)*T+k*(d+2*r)+4*z^2 ≤ z*r+k*(d-k).choose 2 := by
  have hhr : r ≤ z := by omega
  have hkd : k ≤ d := by omega
  have hQ : 43*z^2 ≤ 25*(d-k).choose 2 := by
    have hm : (93*(z:ℝ)/50)*(93*z/50) ≤ ((d:ℝ)-k)*((d:ℝ)-k-1) := by
      have hd : 19*(z:ℝ) ≤ 10*d := by exact_mod_cast hlo
      have hh : 32*(H:ℝ) ≤ z := by exact_mod_cast hshort
      have hkh : (k:ℝ) ≤ H := by exact_mod_cast hkH
      have hz' : 1024 ≤ (z:ℝ) := by exact_mod_cast hz
      apply mul_le_mul <;> linarith
    have he : 43*(z:ℝ)^2 ≤ 25*((d-k).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two, Nat.cast_sub hkd]
      nlinarith only [hm, sq_nonneg (z:ℝ)]
    exact_mod_cast he
  have hcostF : 8*(F*(H-1)) ≤ 5*(k*z^2) := calc
    _ ≤ 8*((s*r)*(H-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hF)
    _ ≤ 8*((s*z)*(H-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhr))
    _ = (8*((H-1)*s))*z := by ring
    _ ≤ (5*(k*z))*z := Nat.mul_le_mul_right _ hmix
    _ = _ := by ring
  have hTH := Nat.mul_le_mul hH hshort
  have hT' : 32*T ≤ k*z := by nlinarith only [hTH, hT]
  have hrow := Nat.mul_le_mul (show s+1 ≤ 2*z by omega) hT'
  have hcostT : 16*((s+1)*T) ≤ k*z^2 := by nlinarith only [hrow]
  have hbase : 128*(r*H+k*(d+2*r)) ≤ k*z^2 := by
    have h1' := Nat.mul_le_mul hhr hH
    have h2' := Nat.mul_le_mul_left k (show 128*(d+2*r+2*z) ≤ z^2 by
      have hz' := Nat.mul_le_mul_right z hz
      nlinarith only [hz', hhi, hhr])
    nlinarith only [h1', h2']
  have hreserve := Nat.mul_le_mul_right z (show 31*z ≤ 32*r by omega)
  have hgain := Nat.mul_le_mul_left k hQ
  have hthree := Nat.mul_le_mul_right (z^2) hk
  nlinarith only [hreserve, hgain, hthree, hcostF, hcostT, hbase]

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

namespace SimsOuterProfile.Witness

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

/-- At a singleton third layer, a fourth height at least three supplies a
quadratic margin for a tail up to twice the fourth height. -/
theorem fourthRank_exponent_margin_of_short_tail (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : P.layout.layerSize 3 = 1)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hk : 3 ≤ P.height 4) (hkH : P.height 4 ≤ m-d-P.layout.layerSize 2)
    (hH : m-d-P.layout.layerSize 2 ≤ 2*P.height 4)
    (hshort : 32*(m-d-P.layout.layerSize 2) ≤ m-d) (hs : P.coreSize ≤ m-d)
    (hmix : 8*((m-d-P.layout.layerSize 2-1)*P.coreSize) ≤ 5*(P.height 4*(m-d)))
    {a : ℕ} (hka : P.height 4 ≤ a) (ha : a ≤ P.layout.layerSize 2) :
    let E := simsPowerArrayExponent P.layout P.radixExponent c + W.jacobiBracketExponent a
    (E : ℝ) + ((m-d : ℕ) : ℝ)^2/3 ≤ higmanExponent (m+1)-m-m := by
  intro E
  let z := m-d
  let r := P.layout.layerSize 2
  let H := z-r
  let k := P.height 4
  let s := P.coreSize
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  have hm : m=d+z := by dsimp only [z] at *; omega
  have hr := secondRank_le_orderComplement (P := P) hc h₁ h₂
  have hzr : r+H=z := by dsimp only [r,H,z] at *; omega
  obtain ⟨hg, hrD, _⟩ := SimsTerminalProjectionWindow.choose_bounds hz hlo hhi hr
  have hrd : r ≤ d := by dsimp only [r,z] at *; omega
  have ht0 := firstTable_le_fourth_charge hka ha hrd hrD hg
  have hpower := W.commonFirst_power_eq hc h₁ h₂
  have htail := W.commonFirst_continuation_le h₁ h₂
  have hfan : F ≤ s*r := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hcost := fourth_continuation_budget (F := F) (T := T) hz hlo hhi hzr hk hkH hH hshort hs hfan
    (twice_higherPairs_le h₁ h₂) hmix
  have htail' : P.sites.higherLeadingCost P.radixExponent+
      (∑ j ∈ Finset.range (c-2), P.sites.positiveExcessCost W.chart.actual (j+1)) ≤
      H*(d.choose 2-r)+F*(H-1)+s*T := by simpa only [ht] using htail
  have hsplit : r*(d.choose 2-r)+H*(d.choose 2-r)+z*r=z*d.choose 2 := by
    rw [← Nat.add_mul, hzr, ← Nat.mul_add, Nat.sub_add_cancel hrD]
  have hNat : E+4*z^2 ≤ z*d.choose 2+d*z := by
    dsimp only [E, jacobiBracketExponent]
    rw [P.2.1.property, hpower]
    change d*z+r*H+T+(simsJacobiFirstTableExponent d r a+_)+_ ≤ _
    change simsJacobiFirstTableExponent d r a+k*(d-k).choose 2 ≤ r*(d.choose 2-r)+k*(d+2*r) at ht0
    change r*H+F*(H-1)+(s+1)*T+k*(d+2*r)+4*z^2 ≤ z*r+k*(d-k).choose 2 at hcost
    rw [Nat.add_mul, one_mul] at hcost
    omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hNat
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_choose_two] at hR
  have hupper : 10*(d:ℝ) ≤ 21*z := by exact_mod_cast hhi
  have hlarge : (1024:ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ) ≤ z := by positivity
  have hm₂ : ((d:ℝ)+z)^2 ≤ (31*(z:ℝ)/10)^2 := by
    rw [sq,sq]; apply mul_le_mul <;> linarith only [hupper,hz₀,Nat.cast_nonneg (α := ℝ) d]
  have hdz := mul_le_mul_of_nonneg_right hupper hz₀
  have hbig := mul_nonneg (sub_nonneg.mpr hlarge) hz₀
  have hcubic := mul_nonneg (sq_nonneg ((d:ℝ)-2*z)) (show 0 ≤ 4*(d:ℝ)+z by positivity)
  change (E:ℝ)+(z:ℝ)^2/3 ≤ _
  conv_rhs => rw [hm]
  unfold higmanExponent
  push_cast
  nlinarith only [hR,hm₂,hdz,hbig,hcubic,hlarge,hupper]

include W in
/-- Summing all realized scalar ranks costs at most one choice per second mark. -/
theorem fourthRank_gWith_le_of_short_tail (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : P.layout.layerSize 3 = 1)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hk : 3 ≤ P.height 4) (hkH : P.height 4 ≤ m-d-P.layout.layerSize 2)
    (hH : m-d-P.layout.layerSize 2 ≤ 2*P.height 4)
    (hshort : 32*(m-d-P.layout.layerSize 2) ≤ m-d) (hs : P.coreSize ≤ m-d)
    (hmix : 8*((m-d-P.layout.layerSize 2-1)*P.coreSize) ≤ 5*(P.height 4*(m-d))) :
    (gWith (fun G => Nonempty (P.Witness G)) (2^m) : ℝ) ≤
      (P.layout.layerSize 2 : ℝ)*2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  let r := P.layout.layerSize 2
  let I := Finset.Icc (max 1 (P.height 4)) (min d r)
  let E (a : ℕ) := simsPowerArrayExponent P.layout P.radixExponent c+W.jacobiBracketExponent a
  let B := higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3
  have h₃ := W.higher_radix_one_of_binaryFirst h₁ (u := 2) le_rfl
  have hsum := (Nat.cast_le (α := ℝ)).mpr (gWith_simsFourthHeightJacobiOuterProfile_le W h₁ h₂ h₃ ht)
  change _ ≤ ((∑ a ∈ I, 2^(E a) : ℕ) : ℝ) at hsum
  push_cast only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hb (a : ℕ) (ha : a ∈ I) : (2 : ℝ)^(E a) ≤ 2^B := by
    obtain ⟨hal, har⟩ := Finset.mem_Icc.mp ha
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply le_sub_iff_add_le.mpr
    exact W.fourthRank_exponent_margin_of_short_tail hc h₁ h₂ ht hz hlo hhi hk hkH hH hshort hs hmix
      ((le_max_right _ _).trans hal) (har.trans (min_le_right _ _))
  have hsum' := Finset.sum_le_sum hb
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum'
  have hcard : I.card ≤ r := by
    dsimp only [I]
    rw [Nat.card_Icc]
    have := min_le_right d r
    have := le_max_left 1 (P.height 4)
    omega
  exact (hsum.trans hsum').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

theorem fourthRank_exponent_margin (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : P.layout.layerSize 3 = 1)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hk : 3 ≤ P.height 4) (hkH : P.height 4 ≤ m-d-P.layout.layerSize 2)
    (hH : m-d-P.layout.layerSize 2 ≤ 2*P.height 4)
    (hshort : 128*(m-d-P.layout.layerSize 2) ≤ m-d) (hs : P.coreSize ≤ m-d)
    (hmix : 8*((m-d-P.layout.layerSize 2-1)*P.coreSize) ≤ 5*(P.height 4*(m-d)))
    {a : ℕ} (hka : P.height 4 ≤ a) (ha : a ≤ P.layout.layerSize 2) :
    let E := simsPowerArrayExponent P.layout P.radixExponent c + W.jacobiBracketExponent a
    (E : ℝ) + ((m-d : ℕ) : ℝ)^2/3 ≤ higmanExponent (m+1)-m-m :=
  W.fourthRank_exponent_margin_of_short_tail hc h₁ h₂ ht hz hlo hhi hk hkH hH (by omega) hs hmix hka ha

include W in
theorem fourthRank_gWith_le (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (h₂ : ∀ j, P.radixExponent 2 j = 1) (ht : P.layout.layerSize 3 = 1)
    (hz : 1024 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hk : 3 ≤ P.height 4) (hkH : P.height 4 ≤ m-d-P.layout.layerSize 2)
    (hH : m-d-P.layout.layerSize 2 ≤ 2*P.height 4)
    (hshort : 128*(m-d-P.layout.layerSize 2) ≤ m-d) (hs : P.coreSize ≤ m-d)
    (hmix : 8*((m-d-P.layout.layerSize 2-1)*P.coreSize) ≤ 5*(P.height 4*(m-d))) :
    (gWith (fun G => Nonempty (P.Witness G)) (2^m) : ℝ) ≤
      (P.layout.layerSize 2 : ℝ)*2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) :=
  W.fourthRank_gWith_le_of_short_tail hc h₁ h₂ ht hz hlo hhi hk hkH hH (by omega) hs hmix

end SimsOuterProfile.Witness
end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.fourthRank_exponent_margin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.fourthRank_exponent_margin
