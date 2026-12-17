module

public import Erdos1160.HigmanSimsBreadthDefect
import all Erdos1160.HigmanSimsBreadthCutoff
import all Erdos1160.HigmanSimsCommonFirstDepth
import all Erdos1160.HigmanSimsRawBreadthDepth

/-!
# Successor heights in the breadth-three and breadth-four remainder
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The shortfall of one successor is bounded by the shortfall summed over
all successors. This holds even when zero layers follow the last mark. -/
theorem Higman.SimsOuterProfile.Witness.successor_defect_le_total {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    {i : ℕ} (hi : i ∈ Finset.Ico 2 c) :
    (m-d-P.layout.layerSize 2)+P.coreSize*P.breadth i ≤ P.coreSize*P.totalBreadth+P.height (i+1) := by
  let I := Finset.Ico 2 c
  have hh : (∑ k ∈ I, P.height (k+1)) = m-d-P.layout.layerSize 2 := by
    dsimp only [I]
    rw [Finset.sum_Ico_add']
    simpa only [Nat.reduceAdd, Finset.Ico_add_one_right_eq_Icc] using P.sum_height_ge_three h₁ h₂
  have hb : (∑ k ∈ I, P.coreSize*P.breadth k) = P.coreSize*P.totalBreadth := by
    rw [← Finset.mul_sum]; rfl
  have hrest := Finset.sum_le_sum (s := I.erase i) (fun k hk =>
    W.successor_le_breadth (i := k) (Finset.mem_of_mem_erase hk))
  have hleft := Finset.add_sum_erase I (fun k => P.height (k+1)) hi
  have hright := Finset.add_sum_erase I (fun k => P.coreSize*P.breadth k) hi
  omega

/-- In breadth three the only positive breadths are two and one. In breadth
four the positive breadths are three and one, two and two, or two, one and
one. Each positive breadth forces a successor of height proportional to the
least core. -/
theorem FourthHeightMiddleRankRemainder.nearCritical_layers {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : FourthHeightMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hz : 1048576 ≤ m-d)
    (hlo : 199*(m-d) ≤ 100*d) (hhi : 10*d ≤ 21*(m-d)) :
    let s := P.coreSize
    let b₄ := if 4 < c then P.breadth 4 else 0
    4 ≤ c ∧
      (∀ i ∈ Finset.Ico 2 c, 0 < P.breadth i ↔ 0 < P.height (i+1)) ∧
      (∀ j ≤ c, 0 < P.height j → j ≤ P.totalBreadth+1) ∧
      ((P.totalBreadth=3 ∧ P.breadth 2=2 ∧ P.breadth 3=1 ∧
        23*s < 20*P.height 3 ∧ 3*s < 20*P.height 4) ∨
       (P.totalBreadth=4 ∧
        ((P.breadth 2=3 ∧ P.breadth 3=1 ∧ b₄=0) ∨
          (P.breadth 2=2 ∧ P.breadth 3=2 ∧ b₄=0) ∨
          (P.breadth 2=2 ∧ P.breadth 3=1 ∧ b₄=1)) ∧
        ∀ i ∈ Finset.Ico 2 c, 5*s*P.breadth i < 5*P.height (i+1)+2*s)) := by
  let s := P.coreSize
  let H := m-d-P.layout.layerSize 2
  let B := P.totalBreadth
  let b₄ := if 4 < c then P.breadth 4 else 0
  obtain ⟨hcoreLo,hocc⟩ := h.nearCritical_height W S hcore hcard hc hcm h₁ hz hlo hhi
  change m-d < 4*s*(s+1) at hcoreLo
  change (B=3 ∧ 43*s < 20*H) ∨ (B=4 ∧ 18*s < 5*H) at hocc
  have hs : 96 ≤ s := by
    by_contra! hs
    have hbound := Nat.mul_le_mul (show 4*s ≤ 380 by omega) (show s+1 ≤ 96 by omega)
    omega
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have hind (i : ℕ) (hi : i ∈ Finset.Ico 2 c) :
      H+s*P.breadth i ≤ s*B+P.height (i+1) := W.successor_defect_le_total h₁ h₂ hi
  have hpos (i : ℕ) (hi : i ∈ Finset.Ico 2 c) :
      0 < P.breadth i ↔ 0 < P.height (i+1) := by
    constructor
    · intro hb
      have hsi := Nat.mul_le_mul_left s (show 1 ≤ P.breadth i from hb)
      have hd := hind i hi
      rcases hocc with ⟨h3,ht⟩ | ⟨h4,ht⟩
      · rw [h3] at hd; omega
      · rw [h4] at hd; omega
    · intro hh
      have he := W.successor_le_breadth hi
      by_contra! hb
      rw [Nat.eq_zero_of_le_zero hb, mul_zero] at he
      omega
  have hold : ¬ (HasSimsOrderedMixedProfile m G ∨ HasSimsRawBreadthPairs m G ∨
      HasSimsVariableWedgeLeastCoreProfile m G) := by
    rintro (ho | hr | hv)
    · exact h.2.2 (Or.inr (Or.inr (Or.inl ho)))
    · exact h.2.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
    · exact h.2.1 (Or.inr hv)
  obtain ⟨_,_,_,hH⟩ := W.nearCritical_bounds_of_orderedMixed_remainder S hcore hcard hc hcm h₁ hz hlo hhi h.1 hold
  change H^2 ≤ 48*(m-d) at hH
  have hwidth : 48*H ≤ m := by
    by_contra! he
    have hprod := Nat.mul_le_mul_right H (show 2304 ≤ H by omega)
    nlinarith only [hprod,hH,he,Nat.sub_le m d]
  have hne := W.third_height_ne_whole_tail_of_middleRank hcard hc h₁ (by omega) hwidth h.1
  have hsum := P.sum_height_ge_three h₁ h₂
  rw [Higman.split_heights hc] at hsum
  change P.height 3+(∑ i ∈ Finset.Icc 4 c, P.height i) = H at hsum
  change P.height 3 ≠ H at hne
  have htail : 0 < ∑ i ∈ Finset.Icc 4 c, P.height i := by omega
  obtain ⟨j,hj,hjpos⟩ := Finset.sum_pos_iff.mp htail
  obtain ⟨hjlo,hjhi⟩ := Finset.mem_Icc.mp hj
  have hc₄ : 4 ≤ c := by omega
  have h₃pos := W.height_pos_of_higher (by decide : 2 ≤ 3) (by omega : 3 ≤ j) hjhi hjpos
  have h₄pos := W.height_pos_of_higher (by decide : 2 ≤ 4) hjlo hjhi hjpos
  have hi₂ : 2 ∈ Finset.Ico 2 c := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hi₃ : 3 ∈ Finset.Ico 2 c := Finset.mem_Ico.mpr ⟨by decide,by omega⟩
  have hb₂pos := (hpos 2 hi₂).mpr h₃pos
  have hb₃pos := (hpos 3 hi₃).mpr h₄pos
  have h₃ : 2 ≤ P.height 3 := by
    have hsi := Nat.mul_le_mul_left s (show 1 ≤ P.breadth 2 from hb₂pos)
    have hd := hind 2 hi₂
    change H+s*P.breadth 2 ≤ s*B+P.height 3 at hd
    rcases hocc with ⟨h3,ht⟩ | ⟨h4,ht⟩
    · rw [h3] at hd; omega
    · rw [h4] at hd; omega
  have hb₂ : 2 ≤ P.breadth 2 := by
    by_contra! he
    have hh := W.third_height_le_one_of_second_breadth h₁ (by omega)
    omega
  have hcut (i : ℕ) (hic : i ≤ c) (hi : 0 < P.height i) : i ≤ B+1 := by
    have ht := W.occupiedSuccessors_lt_breadth_of_two_le_third hc h₁ h₃
    have hu := W.sub_two_le_occupiedSuccessors hic hi
    change P.occupiedSuccessors < B at ht
    omega
  have hblast (i : ℕ) (hi : i ∈ Finset.Ico 2 c) (h : B < i) : P.breadth i=0 := by
    by_contra! he
    have ht := hcut (i+1) (by have := (Finset.mem_Ico.mp hi).2; omega)
      ((hpos i hi).mp (Nat.pos_of_ne_zero he))
    omega
  have hBmax : B ≤ 4 := by rcases hocc with ⟨hb,_⟩ | ⟨hb,_⟩ <;> omega
  have hsum₄ : (∑ i ∈ Finset.Ico 4 c, P.breadth i) = b₄ := by
    dsimp only [b₄]
    split
    · rename_i hi
      rw [Finset.sum_eq_sum_Ico_succ_bot hi]
      have hzero : (∑ i ∈ Finset.Ico (4+1) c, P.breadth i)=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
        exact hblast i (Finset.mem_Ico.mpr ⟨by omega,hhi⟩) (by omega)
      rw [hzero,add_zero]
    · rename_i hi
      rw [Finset.Ico_eq_empty_of_le (by omega : c ≤ 4),Finset.sum_empty]
  have hsumB : B=P.breadth 2+P.breadth 3+b₄ := by
    change (∑ i ∈ Finset.Ico 2 c, P.breadth i) = _
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2<c)]
    change P.breadth 2 + (∑ i ∈ Finset.Ico 3 c, P.breadth i) = _
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 3<c)]
    change P.breadth 2+(P.breadth 3+(∑ i ∈ Finset.Ico 4 c,P.breadth i))=_
    rw [hsum₄,add_assoc]
  refine ⟨hc₄,hpos,hcut,?_⟩
  rcases hocc with ⟨hb,ht⟩ | ⟨hb,ht⟩
  · have hb₂' : P.breadth 2=2 := by omega
    have hb₃' : P.breadth 3=1 := by omega
    have hd₂ := hind 2 hi₂
    have hd₃ := hind 3 hi₃
    rw [hb,hb₂'] at hd₂
    rw [hb,hb₃'] at hd₃
    change H+s*2 ≤ s*3+P.height 3 at hd₂
    change H+s*1 ≤ s*3+P.height 4 at hd₃
    exact Or.inl ⟨hb,hb₂',hb₃',by omega,by omega⟩
  · refine Or.inr ⟨hb,?_,?_⟩
    · change (_ ∧ _ ∧ b₄=0) ∨ (_ ∧ _ ∧ b₄=0) ∨ (_ ∧ _ ∧ b₄=1)
      omega
    · intro i hi
      have hd := hind i hi
      rw [hb] at hd
      nlinarith only [hd,ht]

end Erdos1160

/--
info: 'Erdos1160.FourthHeightMiddleRankRemainder.nearCritical_layers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FourthHeightMiddleRankRemainder.nearCritical_layers
