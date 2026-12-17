module

public import Erdos1160.HigmanSimsFrattiniParityCount
public import Erdos1160.HigmanSimsSingleExcessExhaustion
import all Erdos1160.HigmanSimsFrattiniRankUnion
import all Erdos1160.HigmanSimsFrattiniParity
import all Erdos1160.HigmanSimsFlagMixedSites
public import Erdos1160.HigmanSimsLowRankUnion
import all Erdos1160.HigmanSimsSingleFirstExcess
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsVariableWedgeLeastCore
import all Erdos1160.HigmanSimsLargeLeastCore
import all Erdos1160.HigmanSimsOuterProfile

/-!
# Sum the parity-table families at arbitrary ordinary radices
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- A realized profile fits either its full digit count or the intrinsic
variable-wedge count with an eligible rank. -/
def SimsParityRankBudgetBranch (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  ∃ _W : P.Witness G, (P.totalExponent : ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 ∨
    ∃ S : SimsPrescribedFirstSecond G, P.coreSize = S.flag.length ∧
      S.second.size=P.layout.layerSize 2 ∧ 96 ≤ P.coreSize ∧
      P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2 ∧
      (5*(m-d) ≤ 3*d ∨ (m-d+16384 ≤ 2*d ∧ 3*d ≤ 5*(m-d)) ∨
        (8192 ≤ m-d ∧ 3*d ≤ 5*(m-d) ∧ Nat.card P.sites.Mixed+(P.coreSize-1).choose 2 ≤
          P.coreSize*P.layout.layerSize 2))

/-- The ranks and cutoffs in the joint profile sum. -/
def HasSimsParityRankBudgetProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3 ≤ j.val}) (P : SimsOuterProfile m d.val c.val.val),
    SimsParityRankBudgetBranch P G

/-- A raw low-rank profile contributes for every choice of ordinary radices. -/
theorem hasSimsParityRankBudgetProfile_of_mixed_cost {G : FiniteGrp.{0}}
    (W : P.Witness G) (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (hz : 1048576 ≤ m-d) (hrank : 3*d ≤ 5*(m-d))
    (hpaid : 64*P.coreSize*(P.layout.layerSize 2*P.tailHeight+P.higherPairs) ≤
      (m-d)^3+64*P.firstExcess*d.choose 2) : HasSimsParityRankBudgetProfile m G :=
  ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,Or.inl (W.lowRank_exponent_of_mixed_cost hc hd hz hrank hpaid)⟩

private theorem parityRankBudget_of_low_range {G : FiniteGrp.{0}}
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m) (h₂ : S.second.size=P.layout.layerSize 2)
    (hz : 65536 ≤ m-d) (hlarge : 1048576 ≤ m-d ∨ d ≤ m-d) (hhi : 3*d ≤ 5*(m-d))
    (hbranch : (m-d+16384 ≤ 2*d ∧ 3*d ≤ 5*(m-d)) ∨
      (65536 ≤ m-d ∧ 8*d ≤ 5*(m-d) ∧ Nat.card P.sites.Mixed+(P.coreSize-1).choose 2 ≤
        P.coreSize*P.layout.layerSize 2)) :
    HasSimsParityRankBudgetProfile m G := by
  let s := P.coreSize
  let r := P.layout.layerSize 2
  let z := m-d
  by_cases hw : 96 ≤ s ∧ r+4 ≤ (s-1).choose 2
  · refine ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,Or.inr ⟨S,hcore,h₂,hw.1,hw.2,Or.inr ?_⟩⟩
    rcases hbranch with hmid | ⟨_,_,hF⟩
    · exact Or.inl hmid
    · exact Or.inr ⟨by change 8192 ≤ m-d; omega,hhi,hF⟩
  have hr : r ≤ z := by
    have hsp := first_excess_split (P := P) hc
    have hr := layerSize_le_height P 2
    dsimp only [r,z]; omega
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) hr
    (show s ≤ 95 ∨ ¬ r+4 ≤ (s-1).choose 2 by omega)
  have hsmall : 32*s ≤ z := by
    by_cases h : s ≤ 96
    · dsimp only [z] at *; omega
    · have hproduct := Nat.mul_le_mul_right s (show 96 ≤ s by omega)
      nlinarith only [hproduct,hsq]
  refine ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,Or.inl ?_⟩
  apply W.lowRank_exponent_of_mixed_cost_range hc hd (hlarge.imp_right fun h => ⟨hz,h⟩) hhi
  apply lowRank_mixed_cost_of_core hc
  change 32*s*z^2 ≤ z^3+_
  nlinarith only [Nat.mul_le_mul_right (z^2) hsmall,Nat.zero_le (64*P.firstExcess*d.choose 2)]

/-- The same prescribed chart gives both its intrinsic second rank and its
flag saving, for every list of ordinary radices. -/
theorem SimsPrescribedChart.exists_parityRankProfile {G : Type*} [Group G] [Finite G] (S : SimsPrescribedFirstSecond G)
    (C : SimsPrescribedChart S) (hcard : Nat.card G=2^m) (hd : Group.rank G=d)
    (hw : ∀ t, C.layout.weight t ≤ c) :
    ∃ (P : SimsOuterProfile m d c) (_W : P.Witness G), P.coreSize=S.flag.length ∧
      S.second.size=P.layout.layerSize 2 ∧
      Nat.card P.sites.Mixed+(P.coreSize-1).choose 2 ≤ P.coreSize*P.layout.layerSize 2 := by
  obtain ⟨P,W,hn,hL,hs,hP,_⟩ := C.exists_outerProfile hcard hd hw
  have h₂ := layerSize_eq_of_layout_heq hn hL 2
  exact ⟨P,W,hs,S.second_rank.trans ((C.layer_rank 1).symm.trans h₂.symm),
    transfer_mixed_count hn hL hs hP C.card_mixed_add_flag_pairs_le⟩

/-- The pooled estimate counts all groups below rank five eighths of the
order exponent once its order complement reaches the stated cutoff. -/
theorem hasSimsParityRankBudgetProfile_of_lowRank {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (hcard : Nat.card G=2^m) (hd : Group.rank G=d) (hm : 3 ≤ m)
    (hz : 1048576 ≤ m-d) (hhi : 3*d ≤ 5*(m-d)) : HasSimsParityRankBudgetProfile m G := by
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hcard)
  obtain ⟨P,W,hcore,h₂,hF⟩ := C.exists_parityRankProfile S hcard hd (C.weight_le_of_card hcard)
  apply parityRankBudget_of_low_range W S hcore (by omega) hm le_rfl h₂ (by omega) (Or.inl hz) hhi
  by_cases h : m-d+16384 ≤ 2*d
  · exact Or.inl ⟨h,hhi⟩
  · exact Or.inr ⟨by omega,by omega,hF⟩

/-- The flag and the full digit count cover every group with rank at most
five eighths of its order complement from complement 65536 onward. -/
theorem hasSimsParityRankBudgetProfile_of_finite_lowRank {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (hcard : Nat.card G=2^m) (hd : Group.rank G=d)
    (hz : 65536 ≤ m-d) (hlo : 8*d ≤ 5*(m-d)) : HasSimsParityRankBudgetProfile m G := by
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hcard)
  obtain ⟨P,W,hcore,h₂,hF⟩ := C.exists_parityRankProfile S hcard hd (C.weight_le_of_card hcard)
  exact parityRankBudget_of_low_range W S hcore (by omega) (by omega) le_rfl h₂ hz
    (Or.inr (by omega)) (by omega) (Or.inr ⟨hz,hlo,hF⟩)

/-- From complement 8192 onward every group up to seventeen tenths of its
complement has a counted parity profile. -/
theorem hasSimsParityRankBudgetProfile_of_intermediateRank {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (hcard : Nat.card G=2^m) (hd : Group.rank G=d)
    (hz : 8192 ≤ m-d) (hlo : 10*d ≤ 17*(m-d)) : HasSimsParityRankBudgetProfile m G := by
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hcard)
  obtain ⟨P,W,hcore,h₂,hF⟩ := C.exists_parityRankProfile S hcard hd (C.weight_le_of_card hcard)
  let s := P.coreSize
  let r := P.layout.layerSize 2
  let z := m-d
  have hc : 3 ≤ m := by omega
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,?_⟩
  by_cases hw : 96 ≤ s ∧ r+4 ≤ (s-1).choose 2
  · refine Or.inr ⟨S,hcore,h₂,hw.1,hw.2,?_⟩
    by_cases hhi : 5*z ≤ 3*d
    · exact Or.inl hhi
    · exact Or.inr (Or.inr ⟨hz,by change 3*d ≤ 5*z; omega,hF⟩)
  apply Or.inl
  apply W.finite_small_core_exponent hc (by omega) hz hlo
  have hr : r ≤ z := by
    have hsp := first_excess_split (P := P) hc
    have hr := layerSize_le_height P 2
    dsimp only [r,z]; omega
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement (by change 8192 ≤ z at hz; omega : 3072 ≤ z)
    hr (show s ≤ 95 ∨ ¬ r+4 ≤ (s-1).choose 2 by omega)
  change 50*s ≤ z
  by_cases h : s < 150
  · change 8192 ≤ z at hz; omega
  have hp := Nat.mul_le_mul_right s (show 150 ≤ s by omega)
  nlinarith only [hp,hsq]

/-- Every old binary-second rank profile belongs to the parity count. -/
theorem HasSimsFrattiniRankBudgetProfile.parity {G : FiniteGrp.{0}}
    (h : HasSimsFrattiniRankBudgetProfile m G) (hG : Nat.card G=2^m) : HasSimsParityRankBudgetProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨d,c,P,W,hP⟩ := h
  refine ⟨d,c,P,W,?_⟩
  rcases hP with hraw | ⟨S,he,h₂,hs,hgap,hrank⟩
  · exact Or.inl hraw
  · obtain ⟨_,e,_,_,_⟩ := W.exists_frattiniLeadingTable S h₂
    let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
    have hdim := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_eq_card_basis S.basis,
      Fintype.card_fin,Fintype.card_fin] at hdim
    refine Or.inr ⟨S,he,hdim.symm,hs,hgap,?_⟩
    rcases hrank with high | mid | ⟨hz,hlo,hF⟩
    · exact Or.inl high
    · exact Or.inr (Or.inl mid)
    · exact Or.inr (Or.inr ⟨by omega,by omega,hF⟩)

private theorem parityRankBudget_fixed {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (hm : 100 ≤ m) (hd : d ≤ m) (hc : 3 ≤ c)
    (hG : SimsParityRankBudgetBranch P G) :
    (gWith (SimsParityRankBudgetBranch P) (2^m) : ℝ) ≤ 2^(frattiniRankBudget m) := by
  by_cases hraw : (P.totalExponent : ℝ) ≤ frattiniRankBudget m
  · have hcover := gWith_le_of_order_cover (P := SimsParityRankBudgetBranch P) (Q := fun G => Nonempty (P.Witness G))
      (n := 2^m) (by rintro H _ ⟨V,_⟩; exact ⟨V⟩)
    have h := (Nat.cast_le (α := ℝ)).mpr (hcover.trans (gWith_simsOuterProfile_le P (by omega)))
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hraw)
  obtain ⟨_,h⟩ := hG
  obtain ⟨S,he,h₂,hs,hgap,hrank⟩ := h.resolve_left hraw
  let q := P.coreSize-2
  obtain ⟨l,hl,hcode⟩ := exists_simsWedgeCount_of_triangular_gap (by omega : 2 ≤ P.coreSize-1) hgap
  let F (H : FiniteGrp.{0}) := ∃ V : P.Witness H, HasSimsVariableWedgeLeadingSpan V.chart.firstBinaryTable q l
  have hcover : gWith (SimsParityRankBudgetBranch P) (2^m) ≤ gWith F (2^m) := by
    apply gWith_le_of_order_cover
    rintro H hH ⟨V,hV⟩
    let : Group.IsNilpotent H := (IsPGroup.of_card hH).isNilpotent
    obtain ⟨T,hT,h₂T,_⟩ := hV.resolve_left hraw
    exact ⟨V,V.frattiniParity_variableWedge T h₂T hT l (by omega) hl⟩
  obtain ⟨_,e,_,_,_⟩ := W.exists_frattiniParityTable S h₂
  let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hdim := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hflag := S.isFlag.length_le_rank_add_one
  have hq : q ≤ P.layout.layerSize 2 := by dsimp only [q]; omega
  have hr : P.layout.layerSize 2 ≤ m-d := by
    have hsp := first_excess_split (P := P) hc
    have hr := layerSize_le_height P 2
    omega
  let Y := (P.height 2-P.layout.layerSize 2)*(d.choose 2-P.layout.layerSize 2)
  let A := W.decomposableBracketExponent q+Y
  have hb : (A:ℝ) ≤ (2/27:ℝ)*m^3-5*m^2 := by
    have hpair := W.decomposableBracketExponent_add_highDigits_le q hc
    have hF : Nat.card P.sites.Mixed ≤ P.coreSize*P.layout.layerSize 2 := by
      rw [P.sites.card_mixed]
      exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
    have hf := (Nat.cast_le (α := ℝ)).mpr (hpair.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hF) _) _))
    rcases hrank with high | ⟨lo,hi⟩ | ⟨hz,hlo,hF⟩
    · exact hf.trans (largeCoreBracketExponent_le hm hd hr high hs hq)
    · exact hf.trans (lowRank_wedge_budget hd lo hi hr (by omega : 2 ≤ P.coreSize) hq)
    · have hrel := hpair
      have hsd : P.coreSize ≤ d := Nat.le_of_lt_succ P.2.2.1.isLt
      exact ((Nat.cast_le (α := ℝ)).mpr hrel).trans (flagWedge_intermediateRank_budget (Nat.add_sub_of_le hd)
        (Nat.add_sub_of_le hr) hz hlo (by omega) hsd hq hF)
  have hp := (Nat.cast_le (α := ℝ)).mpr P.powerArrayExponent_le_sq
  have hcost := simsWedgeCount_overhead_le (s := P.coreSize) (by omega : d+P.layout.layerSize 2 ≤ m) hcode
  change 2*l*d*q ≤ m^2+16*m at hcost
  have hcost' : 2*(l:ℝ)*d*q ≤ (m:ℝ)^2+16*m := by exact_mod_cast hcost
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hcap : (↑(simsPowerArrayExponent P.layout P.radixExponent c+(A+2*l*d*q)):ℝ) ≤ frattiniRankBudget m := by
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    push_cast only [Nat.cast_pow] at hp
    dsimp only [frattiniRankBudget]
    nlinarith only [hb,hp,hcost',mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg (α := ℝ) m)]
  have hN := (Nat.cast_le (α := ℝ)).mpr (hcover.trans (gWith_simsVariableWedgeParityOuterProfile_le W q l))
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hN
  apply hN.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simpa only [A,Y,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hcap

/-- One effective Higman term counts every eligible rank and cutoff. -/
theorem gWith_simsParityRankBudgetProfile_le_higman {m : ℕ} (hm : 100 ≤ m) :
    (gWith (HasSimsParityRankBudgetProfile m) (2^m) : ℝ) ≤ 2^(higmanExponent (m+1)-m) := by
  classical
  let C := {j : Fin (m+1) // 3 ≤ j.val}
  let : Fintype C := Fintype.ofFinite _
  let I := Σ d : Fin (m+1), (c : C) × SimsOuterProfile m d.val c.val.val
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) := SimsParityRankBudgetBranch i.2.2
  have hcount (i : I) : (gWith (F i) (2^m) : ℝ) ≤ 2^(frattiniRankBudget m) := by
    by_cases hh : ∃ G : FiniteGrp.{0}, Nat.card G=2^m ∧ F i G
    · obtain ⟨G,hG,h⟩ := hh
      let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
      obtain ⟨W,hW⟩ := h
      exact parityRankBudget_fixed W hm (Nat.le_of_lt_succ i.1.isLt) i.2.1.property ⟨W,hW⟩
    · have hzero : gWith (F i) (2^m)=0 := by
        unfold gWith
        have hempty : {G : FiniteGrp.{0} | Nat.card G=2^m ∧ F i G}=∅ :=
          Set.not_nonempty_iff_eq_empty.mp hh
        rw [hempty,Set.image_empty,Set.ncard_empty]
      rw [hzero,Nat.cast_zero]; positivity
  have hC : Nat.card C ≤ m+1 := (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_fin _)
  have hcard : Nat.card I ≤ 2^(2*m^2+7*m) := by
    have h := card_simsSigma_le (I := Fin (m+1)) (F := fun d => (c : C) × SimsOuterProfile m d.val c.val.val)
      (fun d => (card_simsSigma_le (I := C) (F := fun c => SimsOuterProfile m d.val c.val.val)
        (fun c => card_simsOuterProfile_le_quad_of_cutoff c.property (Nat.le_of_lt_succ c.val.isLt)
          (Nat.le_of_lt_succ d.isLt))).trans (Nat.mul_le_mul_right _ hC))
    rw [Nat.card_fin] at h
    refine h.trans ((Nat.mul_le_mul (Nat.lt_two_pow_self (n := m))
      (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)))).trans_eq ?_)
    simp only [← pow_add]; congr 1; ring
  have hcard' : (Nat.card I : ℝ) ≤ (2:ℝ)^(2*(m:ℝ)^2+7*m) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hcard
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hh
    push_cast at hh; exact hh
  have hsum : gWith (HasSimsParityRankBudgetProfile m) (2^m) ≤ ∑ i, gWith (F i) (2^m) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨d,c,P,h⟩
    exact ⟨⟨d,c,P⟩,h⟩
  calc
    _ ≤ ∑ i : I, (gWith (F i) (2^m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2:ℝ)^(frattiniRankBudget m) := Finset.sum_le_sum fun i _ => hcount i
    _ = (Nat.card I : ℝ)*(2:ℝ)^(frattiniRankBudget m) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2:ℝ)^(2*(m:ℝ)^2+7*m)*(2:ℝ)^(frattiniRankBudget m) := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold frattiniRankBudget higmanExponent
      push_cast
      have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg (α := ℝ) m),hm']

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsParityRankBudgetProfile_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsParityRankBudgetProfile_le_higman

/--
info: 'Erdos1160.Higman.hasSimsParityRankBudgetProfile_of_finite_lowRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsParityRankBudgetProfile_of_finite_lowRank

/--
info: 'Erdos1160.Higman.hasSimsParityRankBudgetProfile_of_intermediateRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsParityRankBudgetProfile_of_intermediateRank
