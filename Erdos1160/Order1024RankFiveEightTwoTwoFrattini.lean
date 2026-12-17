module

public import Erdos1160.RankFiveEightTwoTwoProfileMarking
import all Erdos1160.RankFiveEightTwoTwoProfileWeights
public import Erdos1160.EightTwoTwoPackedActionProfileCover
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The rank-five noncentral cyclic eight times cyclic two squared Frattini count
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N" => EightTwoTwoKernel
local notation "Q" => RankFiveInversionBinaryQuotient

private theorem topMarking {P : FiniteGrp.{0}} (S : GroupExtension N P Q)
    (hc : ∀ x : P, ∃ d b, S.conjAct x = eightTwoTwoFullAut d b 0 mixedSixteenPlaneIdentity) :
    ∃ j, topChart j P := by
  classical
  let φ := S.quotientActionOfCommKernel
  have hrep (a : MulAut N) (ha : a ∈ φ.range) : ∃ i, eightTwoTwoTopAut i = a := by
    obtain ⟨q, rfl⟩ := ha
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    obtain ⟨d, b, he⟩ := hc x
    obtain ⟨i, hi⟩ := exists_eightTwoTwoTopAut d b
    rw [← he, S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hi
    exact ⟨i, hi⟩
  let b (i : Fin 16) : Bool := decide (eightTwoTwoTopAut i ∈ φ.range)
  have hb : b 0 = true := by
    apply decide_eq_true
    rw [eightTwoTwoTopAut_zero]
    exact φ.range.one_mem
  have hbmul (i j : Fin 16) (hi : b i = true) (hj : b j = true) :
      b (eightTwoTwoPackedActionXor (width := 4) i j) = true := by
    apply decide_eq_true
    have hxor : eightTwoTwoPackedActionXor (width := 4) i j = i ^^^ j := by
      apply Fin.ext
      exact (Fin.xor_val_of_two_pow (w := 4) i j).symm
    rw [hxor, eightTwoTwoTopAut_xor]
    exact φ.range.mul_mem (of_decide_eq_true hi) (of_decide_eq_true hj)
  obtain ⟨r, j, hj⟩ := eightTwoTwo_top_profile_cover b hb hbmul
  let row := eightTwoTwoTopProfile r j
  refine ⟨⟨r, j⟩, rankFiveEightTwoTwo_markedChart_of_profile S row eightTwoTwoTopAut
    eightTwoTwoTopAut_zero eightTwoTwoTopAut_xor eightTwoTwoTopAut_injective row.word
    (Fin.ext row.word_zero) (fun v u => Fin.ext ((row.word_add v u).trans
      (Fin.xor_val_of_two_pow (w := 4) (row.word v) (row.word u)).symm))
    (eightTwoTwo_top_profile_word_injective r j) row.word_standard hrep (fun i => ?_)⟩
  rw [← eightTwoTwo_top_profile_mem_iff r j i, hj i]
  change (eightTwoTwoTopAut i ∈ φ.range) ↔ decide (eightTwoTwoTopAut i ∈ φ.range) = true
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

private theorem shearMarking {P : FiniteGrp.{0}} (S : GroupExtension N P Q)
    (hc : ∀ x : P, ∃ (d : Fin 4) (b c : MixedSixteenPlane) (T : MixedSixteenTwoPlaneBasis),
      S.conjAct x = eightTwoTwoFullAut d b c T ∧ b 0 = 0 ∧ c 1 = 0 ∧
        (T = mixedSixteenPlaneIdentity ∨ T = mixedSixteenPlaneShear))
    (ha : ∃ (x : P) (d : Fin 4) (b c : MixedSixteenPlane),
      S.conjAct x = eightTwoTwoFullAut d b c mixedSixteenPlaneShear) :
    ∃ j, shearChart j P := by
  classical
  let φ := S.quotientActionOfCommKernel
  have hrep (a : MulAut N) (ha : a ∈ φ.range) : ∃ i, eightTwoTwoShearAut i = a := by
    obtain ⟨q, rfl⟩ := ha
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    obtain ⟨d, b, c, T, he, hb, hc, hT⟩ := hc x
    obtain ⟨i, hi, _⟩ := exists_eightTwoTwoShearAut d b c T hb hc hT
    rw [← he, S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hi
    exact ⟨i, hi⟩
  obtain ⟨x, d, b₀, c, hx⟩ := ha
  have hsq : S.conjAct x ^ 2 = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, ← map_pow,
      rankFiveInversionBinaryQuotient_square, map_one]
  obtain ⟨hb₀, hc₀⟩ := eightTwoTwoFullAut_shear_involution_rows d b₀ c (hx ▸ hsq)
  obtain ⟨k, hk, hbit⟩ := exists_eightTwoTwoShearAut d b₀ c _ hb₀ hc₀ (Or.inr rfl)
  have hkφ : eightTwoTwoShearAut k ∈ φ.range := by
    rw [hk, ← hx, S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    exact ⟨S.rightHom x, rfl⟩
  let b (i : Fin 32) : Bool := decide (eightTwoTwoShearAut i ∈ φ.range)
  have hb : b 0 = true := by
    apply decide_eq_true
    rw [eightTwoTwoShearAut_zero]
    exact φ.range.one_mem
  have hbmul (i j : Fin 32) (hi : b i = true) (hj : b j = true) :
      b (eightTwoTwoPackedActionXor (width := 5) i j) = true := by
    apply decide_eq_true
    have hxor : eightTwoTwoPackedActionXor (width := 5) i j = i ^^^ j := by
      apply Fin.ext
      exact (Fin.xor_val_of_two_pow (w := 5) i j).symm
    rw [hxor, eightTwoTwoShearAut_xor]
    exact φ.range.mul_mem (of_decide_eq_true hi) (of_decide_eq_true hj)
  obtain ⟨r, j, hj⟩ := eightTwoTwo_shear_profile_cover b hb hbmul
  let row := eightTwoTwoShearProfile r j
  have hlarge : 2 ^ 16 ≤ row.mask := by
    by_contra! h
    have hklarge : 16 ≤ k.val := (by decide +kernel :
      ∀ z : Fin 32, z.val.testBit 4 = true → 16 ≤ z.val) k (hbit rfl)
    have hsmall := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hklarge))
    have hyes : row.mask.testBit k.val = true := (hj k).trans (decide_eq_true hkφ)
    exact Bool.false_ne_true (hsmall.symm.trans hyes)
  refine ⟨⟨⟨r, j⟩, hlarge⟩, rankFiveEightTwoTwo_markedChart_of_profile S row eightTwoTwoShearAut
    eightTwoTwoShearAut_zero eightTwoTwoShearAut_xor eightTwoTwoShearAut_injective row.word
    (Fin.ext row.word_zero) (fun v u => Fin.ext ((row.word_add v u).trans
      (Fin.xor_val_of_two_pow (w := 5) (row.word v) (row.word u)).symm))
    (eightTwoTwo_shear_profile_word_injective r j) row.word_standard hrep (fun i => ?_)⟩
  rw [← eightTwoTwo_shear_profile_mem_iff r j i, hj i]
  change (eightTwoTwoShearAut i ∈ φ.range) ↔ decide (eightTwoTwoShearAut i ∈ φ.range) = true
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
/-- The noncentral cyclic-eight times cyclic-two squared kernel has at
most the sum of the checked marked action-profile charges. -/
theorem order1024_rank_five_eight_two_two_noncentral_frattini_le :
    gWith RankFiveEightTwoTwoNoncentralFrattini 1024 ≤ 138479821389824 := by
  let D : TopIndex ⊕ ShearIndex → FiniteGrp.{0} → Prop := Sum.elim topChart shearChart
  let B : TopIndex ⊕ ShearIndex → ℕ := Sum.elim topBound shearBound
  have hcover (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
      (h : RankFiveEightTwoTwoNoncentralFrattini P) : ∃ i, D i P := by
    obtain ⟨S, _, htop | ⟨hshear, hactive⟩⟩ := rankFiveEightTwoTwo_extension_cover P hP h
    · obtain ⟨j, hj⟩ := topMarking S htop
      exact ⟨Sum.inl j, hj⟩
    · obtain ⟨j, hj⟩ := shearMarking S hshear hactive
      exact ⟨Sum.inr j, hj⟩
  have hB (j : TopIndex ⊕ ShearIndex) : gWith (D j) 1024 ≤ B j := by
    rcases j with i | i
    · exact topChart_le i
    · exact shearChart_le i
  calc
    _ ≤ ∑ j : TopIndex ⊕ ShearIndex, gWith (D j) 1024 :=
      Higman.gWith_le_sum_of_order_cover D hcover
    _ ≤ ∑ j : TopIndex ⊕ ShearIndex, B j := Finset.sum_le_sum fun j _ => hB j
    _ = _ := by decide +kernel

end Erdos1160

/--
info: 'Erdos1160.order1024_rank_five_eight_two_two_noncentral_frattini_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_five_eight_two_two_noncentral_frattini_le
