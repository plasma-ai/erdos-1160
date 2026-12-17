module

public import Erdos1160.HigmanSimsFlagWedgeBudget
import all Erdos1160.HigmanSimsVariableWedgeLeastCore
import all Erdos1160.HigmanSimsLargeLeastCore
import all Erdos1160.HigmanSimsOuterProfile

/-!
# Sum the low-rank and off-critical families in one allowance
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

private noncomputable abbrev rankBudget (m : ℕ) : ℝ := (2/27:ℝ)*m^3-(5/2)*m^2

/-- A realized profile fits either its full digit count or the intrinsic
variable-wedge count with an eligible rank. -/
def SimsRankBudgetBranch (P : SimsOuterProfile m d c) (G : FiniteGrp.{0}) : Prop :=
  ∃ _W : P.Witness G, (P.totalExponent : ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 ∨
    ∃ S : SimsPrescribedFirstSecond G, P.coreSize = S.flag.length ∧
      (∀ j, P.radixExponent 1 j = 1) ∧ 96 ≤ P.coreSize ∧
      P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2 ∧
      (5*(m-d) ≤ 3*d ∨ (m-d+16384 ≤ 2*d ∧ 3*d ≤ 5*(m-d)) ∨
        (1048576 ≤ m-d ∧ 5*d ≤ 3*(m-d) ∧ Nat.card P.sites.Mixed+(P.coreSize-1).choose 2 ≤
          P.coreSize*P.layout.layerSize 2))

/-- The ranks and cutoffs in the joint profile sum. -/
def HasSimsRankBudgetProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m+1)) (c : {j : Fin (m+1) // 3 ≤ j.val}) (P : SimsOuterProfile m d.val c.val.val),
    SimsRankBudgetBranch P G

/-- A raw low-rank profile contributes for every choice of ordinary radices. -/
theorem hasSimsRankBudgetProfile_of_mixed_cost {G : FiniteGrp.{0}}
    (W : P.Witness G) (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (hz : 1048576 ≤ m-d) (hrank : 3*d ≤ 5*(m-d))
    (hpaid : 64*P.coreSize*(P.layout.layerSize 2*P.tailHeight+P.higherPairs) ≤
      (m-d)^3+64*P.firstExcess*d.choose 2) : HasSimsRankBudgetProfile m G :=
  ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,Or.inl (W.lowRank_exponent_of_mixed_cost hc hd hz hrank hpaid)⟩

private theorem rankBudget_of_binary_low_range {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (hz : 1048576 ≤ m-d) (hhi : 3*d ≤ 5*(m-d))
    (hbranch : (m-d+16384 ≤ 2*d ∧ 3*d ≤ 5*(m-d)) ∨
      (1048576 ≤ m-d ∧ 5*d ≤ 3*(m-d) ∧ Nat.card P.sites.Mixed+(P.coreSize-1).choose 2 ≤
        P.coreSize*P.layout.layerSize 2)) :
    HasSimsRankBudgetProfile m G := by
  let s := P.coreSize
  let r := P.layout.layerSize 2
  let z := m-d
  by_cases hw : 96 ≤ s ∧ r+4 ≤ (s-1).choose 2
  · exact ⟨⟨d,by omega⟩,⟨⟨c,by omega⟩,hc⟩,P,W,Or.inr ⟨S,hcore,h₁,hw.1,hw.2,Or.inr hbranch⟩⟩
  have hr : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁
    (W.second_radix_one_of_binaryFirst h₁)
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) hr
    (show s ≤ 95 ∨ ¬ r+4 ≤ (s-1).choose 2 by omega)
  have hsmall : 32*s ≤ z := by
    by_cases h : s ≤ 96
    · dsimp only [z] at *; omega
    · have hproduct := Nat.mul_le_mul_right s (show 96 ≤ s by omega)
      nlinarith only [hproduct,hsq]
  apply hasSimsRankBudgetProfile_of_mixed_cost W hd hc hcm hz hhi
  apply lowRank_mixed_cost_of_core hc
  change 32*s*z^2 ≤ z^3+_
  nlinarith only [Nat.mul_le_mul_right (z^2) hsmall,Nat.zero_le (64*P.firstExcess*d.choose 2)]

/-- Every binary-first least-core chart is included between one third of the
order exponent up to a constant, and five eighths of the exponent. -/
theorem hasSimsRankBudgetProfile_of_binaryLowRank {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (hz : 1048576 ≤ m-d) (hlo : m-d+16384 ≤ 2*d) (hhi : 3*d ≤ 5*(m-d)) :
    HasSimsRankBudgetProfile m G :=
  rankBudget_of_binary_low_range W S hcore hd hc hcm h₁ hz hhi (Or.inl ⟨hlo,hhi⟩)

private theorem binaryFirst_transfer {c' : ℕ} {P' : SimsOuterProfile m d c'} {G : Type}
    [Group G] [Finite G] (W : P.Witness G) (V : P'.Witness G) (h₁ : ∀ j, P.radixExponent 1 j = 1) :
    ∀ j, P'.radixExponent 1 j = 1 := by
  have ha := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0 < 1)
  have hb := V.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0 < 1)
  rw [W.radix] at ha
  rw [V.radix] at hb
  have he := Nat.pow_right_injective (by decide : 2 ≤ 2) (ha.symm.trans hb)
  have hsum : (∑ j, P'.radixExponent 1 j) = d := by
    simpa only [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      P.2.1.property,Nat.cast_id] using he.symm
  intro j
  have hmin (k : Fin (P'.layout.layerSize 1)) : 1 ≤ P'.radixExponent 1 k := P'.1.one_le_blocksFun _
  by_contra! hh
  have hl := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : Fin (P'.layout.layerSize 1) => (1 : ℕ))
    (g := P'.radixExponent 1) (fun k _ => hmin k) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hmin j) hh.symm⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    P'.2.1.property,hsum,Nat.cast_id,lt_self_iff_false] at hl

/-- Every binary-first chart below rank five eighths of the order exponent
has a counted prescribed chart. The construction uses the actual flag on the
same group to align the selected mixed positions. -/
theorem hasSimsRankBudgetProfile_of_binary_below {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hcard : Nat.card G = 2^m) (hd : Group.rank G = d) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hz : 1048576 ≤ m-d) (hhi : 3*d ≤ 5*(m-d)) :
    HasSimsRankBudgetProfile m G := by
  by_cases hlo : m-d+16384 ≤ 2*d
  · exact hasSimsRankBudgetProfile_of_binaryLowRank W S hcore (by omega) hc hcm h₁ hz hlo hhi
  obtain ⟨C⟩ := S.nonempty_chart (IsPGroup.of_card hcard)
  obtain ⟨P',V,he,hF⟩ := C.exists_outerProfile_with_flag_pairs hcard hd (C.weight_le_of_card hcard)
  exact rankBudget_of_binary_low_range V S he (by omega) (by omega) le_rfl (binaryFirst_transfer W V h₁)
    hz hhi (Or.inr ⟨hz,by omega,hF⟩)

/-- The existing off-critical and large-core families occupy the same sum. -/
theorem hasSimsRankBudgetProfile_of_offCritical_or_variableWedge {G : FiniteGrp.{0}}
    (hG : Nat.card G = 2^m) (h : HasSimsOffCriticalBinaryProfile m G ∨
      HasSimsVariableWedgeLeastCoreProfile m G) : HasSimsRankBudgetProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  rcases h with ⟨d,c,P,⟨W⟩,hP⟩ | ⟨d,c,P,W,S,hP,he⟩
  · exact ⟨d,c,P,W,Or.inl (hP.exponent_le W c.property (Nat.le_of_lt_succ d.isLt))⟩
  · exact ⟨d,c,P,W,Or.inr ⟨S,he,hP.binaryFirst,hP.core,hP.gap,Or.inl hP.rank⟩⟩

private theorem rankBudget_fixed {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (hm : 100 ≤ m) (hd : d ≤ m) (hc : 3 ≤ c)
    (hG : SimsRankBudgetBranch P G) :
    (gWith (SimsRankBudgetBranch P) (2^m) : ℝ) ≤ 2^(rankBudget m) := by
  by_cases hraw : (P.totalExponent : ℝ) ≤ rankBudget m
  · have hcover := gWith_le_of_order_cover (P := SimsRankBudgetBranch P) (Q := fun G => Nonempty (P.Witness G))
      (n := 2^m) (by rintro H _ ⟨V,_⟩; exact ⟨V⟩)
    have h := (Nat.cast_le (α := ℝ)).mpr (hcover.trans (gWith_simsOuterProfile_le P (by omega)))
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hraw)
  obtain ⟨_,h⟩ := hG
  obtain ⟨S,he,h₁,hs,hgap,hrank⟩ := h.resolve_left hraw
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  let q := P.coreSize-2
  obtain ⟨l,hl,hcode⟩ := exists_simsWedgeCount_of_triangular_gap (by omega : 2 ≤ P.coreSize-1) hgap
  let F (H : FiniteGrp.{0}) := ∃ V : P.Witness H, HasSimsVariableWedgeLeadingSpan V.chart.firstBinaryTable q l
  have hcover : gWith (SimsRankBudgetBranch P) (2^m) ≤ gWith F (2^m) := by
    apply gWith_le_of_order_cover
    rintro H hH ⟨V,hV⟩
    let : Group.IsNilpotent H := (IsPGroup.of_card hH).isNilpotent
    obtain ⟨T,hT,_⟩ := hV.resolve_left hraw
    obtain ⟨D⟩ := V.nonempty_binaryLeadingData h₁ h₂
    exact ⟨V,(leastCore_variableWedge D T hT l (by omega) hl).2⟩
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData h₁ h₂
  have hq := (leastCore_variableWedge D S he l (by omega) hl).1
  have hr : P.layout.layerSize 2 ≤ m-d := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  let A := W.decomposableBracketExponent q
  have hb : (A:ℝ) ≤ (2/27:ℝ)*m^3-5*m^2 := by
    have hf := (Nat.cast_le (α := ℝ)).mpr (W.decomposableBracketExponent_le_height q h₁ h₂)
    rcases hrank with high | ⟨lo,hi⟩ | ⟨hz,hlo,hF⟩
    · exact hf.trans (largeCoreBracketExponent_le hm hd hr high hs hq)
    · exact hf.trans (lowRank_wedge_budget hd lo hi hr (by omega : 2 ≤ P.coreSize) hq)
    · have hpair := W.decomposableBracketExponent_le_selectedPairs q h₁ h₂
      have hT := simsHigherHeightPairs_le_half P.height c
      rw [P.sum_height_ge_three h₁ h₂] at hT
      have hrel := hpair.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hT) _)
      have hsd : P.coreSize ≤ d := Nat.le_of_lt_succ P.2.2.1.isLt
      exact ((Nat.cast_le (α := ℝ)).mpr hrel).trans (flagWedge_lowRank_budget (Nat.add_sub_of_le hd)
        (Nat.add_sub_of_le hr) hz hlo (by omega) hsd hq hF)
  have hp := (Nat.cast_le (α := ℝ)).mpr P.powerArrayExponent_le_sq
  have hcost := simsWedgeCount_overhead_le (s := P.coreSize) (by omega : d+P.layout.layerSize 2 ≤ m) hcode
  change 2*l*d*q ≤ m^2+16*m at hcost
  have hcost' : 2*(l:ℝ)*d*q ≤ (m:ℝ)^2+16*m := by exact_mod_cast hcost
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hcap : (↑(simsPowerArrayExponent P.layout P.radixExponent c+(A+2*l*d*q)):ℝ) ≤ rankBudget m := by
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    push_cast only [Nat.cast_pow] at hp
    dsimp only [rankBudget]
    nlinarith only [hb,hp,hcost',mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg (α := ℝ) m)]
  have hN := (Nat.cast_le (α := ℝ)).mpr (hcover.trans (gWith_simsVariableWedgeOuterProfile_le W q l h₂))
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast] at hN
  exact hN.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hcap)

/-- One effective Higman term counts every eligible rank and cutoff. -/
theorem gWith_simsRankBudgetProfile_le_higman {m : ℕ} (hm : 100 ≤ m) :
    (gWith (HasSimsRankBudgetProfile m) (2^m) : ℝ) ≤ 2^(higmanExponent (m+1)-m) := by
  classical
  let C := {j : Fin (m+1) // 3 ≤ j.val}
  let : Fintype C := Fintype.ofFinite _
  let I := Σ d : Fin (m+1), (c : C) × SimsOuterProfile m d.val c.val.val
  let : Fintype I := Fintype.ofFinite _
  let F (i : I) := SimsRankBudgetBranch i.2.2
  have hcount (i : I) : (gWith (F i) (2^m) : ℝ) ≤ 2^(rankBudget m) := by
    by_cases hh : ∃ G : FiniteGrp.{0}, Nat.card G=2^m ∧ F i G
    · obtain ⟨G,hG,h⟩ := hh
      let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
      obtain ⟨W,hW⟩ := h
      exact rankBudget_fixed W hm (Nat.le_of_lt_succ i.1.isLt) i.2.1.property ⟨W,hW⟩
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
  have hsum : gWith (HasSimsRankBudgetProfile m) (2^m) ≤ ∑ i, gWith (F i) (2^m) := by
    apply gWith_le_sum_of_order_cover
    rintro G _ ⟨d,c,P,h⟩
    exact ⟨⟨d,c,P⟩,h⟩
  calc
    _ ≤ ∑ i : I, (gWith (F i) (2^m) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _ : I, (2:ℝ)^(rankBudget m) := Finset.sum_le_sum fun i _ => hcount i
    _ = (Nat.card I : ℝ)*(2:ℝ)^(rankBudget m) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2:ℝ)^(2*(m:ℝ)^2+7*m)*(2:ℝ)^(rankBudget m) := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold rankBudget higmanExponent
      push_cast
      have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg (α := ℝ) m),hm']

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsRankBudgetProfile_le_higman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsRankBudgetProfile_le_higman
