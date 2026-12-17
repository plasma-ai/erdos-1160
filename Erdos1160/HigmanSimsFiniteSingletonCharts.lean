module

public import Erdos1160.HigmanSimsFiniteSingletonBudget
public import Erdos1160.HigmanSimsFiniteThirdRankRemainder
public import Erdos1160.HigmanSimsMillionRemainder
import all Erdos1160.HigmanSimsFiniteMixedTailCharts
import Erdos1160.HigmanSimsFiniteSingletonBreadthThree
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsThirdBreadthRank
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsShallowLeastCore

/-! # The finite binary critical rank interval -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The second breadth is nonzero when the third factor is occupied. A singleton
third factor uses only one of the associated height bits. -/
theorem SimsOuterProfile.Witness.finite_singleton_tail {m d c : ℕ}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] {P : SimsOuterProfile m d c} (W : P.Witness G)
    (hc : 3≤c) (ht : P.height 3=1) :
    P.tailHeight≤P.coreSize*(P.totalBreadth-1)+1 := by
  let H := P.tailHeight
  let s := P.coreSize
  let B := P.totalBreadth
  have hsum := tail_add_secondBreadth_le W hc
  change H+s*P.breadth 2≤s*B+P.height 3 at hsum
  have hi : 2 ∈ Finset.Ico 2 c := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hpos : 1≤P.breadth 2 := by
    have hh := W.successor_le_breadth hi
    change P.height 3≤s*P.breadth 2 at hh
    by_contra! hh'
    rw [show P.breadth 2=0 by omega,Nat.mul_zero] at hh
    omega
  have hm := Nat.mul_le_mul_left s hpos
  have he := congrArg (s*·) (Nat.sub_add_cancel (show 1≤B from hpos.trans (Finset.single_le_sum (f := P.breadth) (fun _ _ => Nat.zero_le _) hi)))
  rw [Nat.mul_add,Nat.mul_one] at he
  rw [Nat.mul_one] at hm
  change H≤s*(B-1)+1
  omega

/-- At breadth at least three, a binary group with a singleton third factor
pays the logarithmic profile budget at the finite rank threshold. -/
theorem finite_singleton_raw_or_wedge_of_complement_8192 {m d c : ℕ} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    {P : SimsOuterProfile m d c} (W : P.Witness G) (hc : 3≤c) (hcm : c≤m)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize=S.flag.length)
    (hsecond : S.second.size=P.layout.layerSize 2)
    (h₁ : ∀ i, P.radixExponent 1 i=1) (ht : P.height 3=1) (hB : 3≤P.totalBreadth)
    (hz : 8192≤m-d) (hlo : 389*(m-d)≤200*d) (hhi : 200*d≤411*(m-d)) :
    HasSimsLogProfile m G := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  let Q := (d-s).choose 2
  change 8192≤z at hz
  change 389*z≤200*d at hlo
  change 200*d≤411*z at hhi
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have hx : P.firstExcess=0 := by
    have hheight : P.height 1=d := by
      change (∑ i, P.radixExponent 1 i)=d
      simp [h₁,P.2.1.property]
    change P.height 1-d=0
    omega
  have h₂ht : P.height 2=r := by change (∑ j, P.radixExponent 2 j)=r; simp [h₂,r]
  have ho := first_excess_split (P := P) hc
  change d+P.firstExcess+P.height 2+H=m at ho
  have horder : r+H=z := by omega
  change 3≤B at hB
  have hshort : H≤s*(B-1)+1 := W.finite_singleton_tail hc ht
  refine ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,?_⟩
  by_cases hw : 96≤s ∧ r+4≤(s-1).choose 2
  · exact Or.inr ⟨W,Or.inr ⟨S,hcore,hsecond,hw.1,hw.2,Or.inl (show 5*z≤3*d by omega)⟩⟩
  have htri : s≤95 ∨ ¬r+4≤(s-1).choose 2 := by omega
  have hzR : (8192:ℝ)≤z := by exact_mod_cast hz
  have horderR : (r:ℝ)+H=z := by exact_mod_cast horder
  have hcoreR := finite_mixed_tail_core_cast htri
  have hsz := finite_mixed_tail_core_fraction hzR (Nat.cast_nonneg s)
    (show (r:ℝ)≤z by exact_mod_cast (show r≤z by omega)) hcoreR
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hq : (37/20:ℝ)*(z:ℝ)^2≤Q ∧ (d:ℝ)*(d-1)+(179/100:ℝ)*(z:ℝ)^2≤3*Q := by
    dsimp only [Q]; rw [Nat.cast_choose_two,Nat.cast_sub hsd]
    exact finite_singleton_small_complement_pairs hzR (Nat.cast_nonneg s) hsz
      (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  have hT : 2*T≤H^2 := by
    have hh := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (simsHigherHeightPairs_le_half P.height c)
    change T*2≤H^2 at hh
    omega
  have hTR : 2*(T:ℝ)≤(H:ℝ)^2 := by exact_mod_cast hT
  have hfan := (Nat.cast_le (α := ℝ)).mpr P.sites.three_mul_card_mixed_le
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_choose_two] at hfan
  have hfanR : 3*(F:ℝ)≤((s:ℝ)+1)*s*((s:ℝ)-1) := by dsimp only [F,s]; nlinarith only [hfan]
  have hshortR := (Nat.cast_le (α := ℝ)).mpr hshort
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1≤B by omega),Nat.cast_one] at hshortR
  have hbulk := W.finite_mixed_tail_charge hc hz htri
  change ((F*H+s*T+H^2:ℕ):ℝ)≤(1401/1000:ℝ)*(z:ℝ)^2*B at hbulk
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at hbulk
  have hcharge := finite_singleton_short_tail_charge hzR (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    (Nat.cast_nonneg F) (Nat.cast_nonneg H) (by exact_mod_cast hB) horderR.le hshortR hTR hcoreR hfanR
  have hthree (hb : (B:ℝ)=3) : (F:ℝ)*H+s*T≤(271/100:ℝ)*(z:ℝ)^2 := by
    rw [hb] at hshortR
    exact finite_singleton_breadth_three_cost hzR (Nat.cast_nonneg r) (Nat.cast_nonneg s)
      (Nat.cast_nonneg F) (Nat.cast_nonneg H) horderR (by nlinarith only [hshortR]) hTR hcoreR hfanR
  have hcases : (B:ℝ)=3 ∨ 4≤(B:ℝ) := by
    rcases (show B=3 ∨ 4≤B by omega) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have wp := finite_singleton_small_complement_credit hzR (Nat.cast_nonneg d) (by exact_mod_cast hhi)
    (Nat.cast_nonneg s) hsz (Nat.cast_nonneg r) (Nat.cast_nonneg H) horderR hcases
    hshortR hq.1 hq.2 hbulk hcharge hthree
  have hcost := W.totalExponent_add_firstExcess_le_ordered hc
  change P.totalExponent+P.firstExcess*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 at hcost
  rw [hx,Nat.zero_mul,Nat.add_zero] at hcost
  have hR := (Nat.cast_le (α := ℝ)).mpr hcost
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  refine Or.inl ⟨⟨W⟩,?_⟩
  apply two_excess_base_with_linear (z := (z:ℝ)) (d := (d:ℝ)) (by exact_mod_cast (show 256≤m by omega))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hdz)
  nlinarith only [hR,wp,Nat.cast_nonneg (α := ℝ) m]

/-- The earlier rank interval is inside the smaller-complement estimate. -/
theorem finite_singleton_wide_raw_or_wedge {m d c : ℕ} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    {P : SimsOuterProfile m d c} (W : P.Witness G) (hc : 3≤c) (hcm : c≤m)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize=S.flag.length)
    (hsecond : S.second.size=P.layout.layerSize 2)
    (h₁ : ∀ i, P.radixExponent 1 i=1) (ht : P.height 3=1) (hB : 3≤P.totalBreadth)
    (hz : 65536≤m-d) (hlo : 79*(m-d)≤40*d) (hhi : 40*d≤81*(m-d)) :
    HasSimsLogProfile m G :=
  finite_singleton_raw_or_wedge_of_complement_8192 W hc hcm S hcore hsecond h₁ ht hB
    (by omega) (by omega) (by omega)

/-- The one-percent rank interval is contained in the wider singleton estimate. -/
theorem finite_singleton_raw_or_wedge {m d c : ℕ} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    {P : SimsOuterProfile m d c} (W : P.Witness G) (hc : 3≤c) (hcm : c≤m)
    (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize=S.flag.length)
    (hsecond : S.second.size=P.layout.layerSize 2)
    (h₁ : ∀ i, P.radixExponent 1 i=1) (ht : P.height 3=1) (hB : 3≤P.totalBreadth)
    (hz : 65536≤m-d) (hlo : 199*(m-d)≤100*d) (hhi : 100*d≤201*(m-d)) :
    HasSimsLogProfile m G :=
  finite_singleton_wide_raw_or_wedge W hc hcm S hcore hsecond h₁ ht hB hz (by omega) (by omega)

end Erdos1160.Higman
