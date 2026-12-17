module

public import Erdos1160.HigmanSimsBreadthCutoff
import all Erdos1160.HigmanSimsBreadthCutoff
public import Erdos1160.HigmanSimsTerminalThirdExclusion
public import Erdos1160.HigmanSimsFourthRankWindow
public import Erdos1160.HigmanSimsDoubleFourth
public import Erdos1160.HigmanSimsLargeLeastCore
import all Erdos1160.HigmanSimsCommonFirstDepth

/-!
# Cover the near-critical groups with total breadth two
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ}

/-- A cutoff-four profile whose fourth-layer height pays for its scalar count. -/
structure SimsFourthHeightAtFour (P : SimsOuterProfile m d 4) : Prop where
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  third : P.height 3 = 1
  fourth : 3 ≤ P.height 4
  heightBound : 1024 ≤ m-d
  lower : 19*(m-d) ≤ 10*d
  upper : 10*d ≤ 21*(m-d)
  core : 2*P.coreSize ≤ m-d+8
  short : 128*(m-d-P.layout.layerSize 2) ≤ m-d

/-- A cutoff-four profile with tail at most one thirty-second of the generating-rank complement. -/
structure SimsPaidFourthHeightAtFour (P : SimsOuterProfile m d 4) : Prop where
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  third : P.height 3 = 1
  fourth : 3 ≤ P.height 4
  heightBound : 1024 ≤ m-d
  lower : 19*(m-d) ≤ 10*d
  upper : 10*d ≤ 21*(m-d)
  core : 2*P.coreSize ≤ m-d+8
  short : 32*(m-d-P.layout.layerSize 2) ≤ m-d

/-- The original short-tail profile satisfies the larger counted window. -/
theorem SimsFourthHeightAtFour.toPaid {P : SimsOuterProfile m d 4} (A : SimsFourthHeightAtFour P) :
    SimsPaidFourthHeightAtFour P :=
  ⟨A.binaryFirst,A.third,A.fourth,A.heightBound,A.lower,A.upper,A.core,by have := A.short; omega⟩

/-- Groups admitting a cutoff-four profile with paid fourth height. -/
def HasSimsFourthHeightAtFour (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : ℕ) (P : SimsOuterProfile m d 4), Nonempty (P.Witness G) ∧ SimsPaidFourthHeightAtFour P

private theorem cutoffFour_sum {Q : SimsOuterProfile m d 4} (h₁ : ∀ j, Q.radixExponent 1 j = 1)
    (h₂ : ∀ j, Q.radixExponent 2 j = 1) : Q.height 3+Q.height 4 = m-d-Q.layout.layerSize 2 := by
  have h := Q.sum_height_ge_three h₁ h₂
  rw [show Finset.Icc 3 4 = {3,4} by decide] at h
  simpa only [Finset.sum_insert (by decide : 3 ∉ ({4} : Finset ℕ)), Finset.sum_singleton] using h

namespace SimsOuterProfile.Witness

variable {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]

/-- In the original middle-rank remainder a near-critical breadth-two witness
can be read at cutoff four, even when the original code has trailing empty layers. -/
theorem nearCritical_breadthTwo_cover (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hb : P.totalBreadth ≤ 2)
    (hz : 1048576 ≤ m-d) (hlo : 19*(m-d) ≤ 10*d) (hhi : 10*d ≤ 21*(m-d))
    (hh : (m-d-P.layout.layerSize 2)^2 ≤ 48*(m-d)) (hG : NonabelianMiddleRankFamily m G) :
    HasSimsSmallCoreDoubleFourth m G ∨ HasSimsFourthHeightAtFour m G ∨ HasSimsLargeLeastCoreProfile m G := by
  let H := m-d-P.layout.layerSize 2
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have hw (p : Fin P.size) : P.layout.weight p ≤ 4 := by
    have := W.weight_le_two_add_totalBreadth p
    omega
  let Q := W.atCutoff hw
  let V := W.witnessAtCutoff hw
  have hsum : P.height 3+P.height 4=H := cutoffFour_sum (Q := Q) h₁ h₂
  have hshort : 128*H ≤ m-d := by
    change H^2 ≤ 48*(m-d) at hh
    by_contra! hn
    have hmul := Nat.mul_le_mul_right H (show 8192 ≤ H by omega)
    nlinarith only [hh, hn, hmul]
  have h3 := W.three_le_higherHeight_of_middleRank hcard hc h₁ hG
  change 3 ≤ H at h3
  have hθ := W.third_height_ne_whole_tail_of_middleRank hcard hc h₁ (by omega)
    (show 48*H ≤ m by omega) hG
  change P.height 3 ≠ H at hθ
  have h4 : 0 < P.height 4 := by omega
  have hc4 : 4 ≤ c := by
    by_contra! h
    let : IsEmpty (Fin (P.layout.layerSize 4)) := ⟨fun j => by
      have he := P.2.1.val.property (P.layout.locate 4 j)
      rw [P.layout.locate_weight] at he
      omega⟩
    have hzero : P.height 4=0 := Finset.sum_of_isEmpty _
    omega
  have hocc := W.sub_two_le_occupiedSuccessors hc4 h4
  have ht : P.height 3 = 1 := by
    have hht := W.height_pos_of_higher (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) hc4 h4
    by_contra! he
    have hsave := W.occupiedSuccessors_lt_breadth_of_two_le_third hc h₁ (by omega)
    omega
  have hr := secondRank_le_orderComplement (P := P) hc h₁ h₂
  by_cases hs : 2*P.coreSize ≤ m-d+8
  · by_cases hk : P.height 4=2
    · exact Or.inl ⟨d, Q, V, ⟨h₁, h₂, ht, hk⟩, by omega, hlo, hhi, hs⟩
    · exact Or.inr (Or.inl ⟨d, Q, ⟨V⟩, h₁, ht, by change 3 ≤ P.height 4; omega,
        by omega, hlo, hhi, hs, by change 32*H ≤ m-d; omega⟩)
  · have hlarge : SimsLargeLeastCoreShape Q :=
      ⟨by omega, h₁, h₂, by change 96 ≤ P.coreSize; omega,
        by change P.layout.layerSize 2+6 ≤ 2*(P.coreSize-1); omega⟩
    exact Or.inr (Or.inr ⟨⟨d, by omega⟩, ⟨⟨4, by omega⟩, by change 3 ≤ 4; decide⟩, Q, V, S, hlarge, hcore⟩)

end SimsOuterProfile.Witness

namespace SimsPaidFourthHeightAtFour

variable {P : SimsOuterProfile m d 4}

/-- The exact scalar-rank count on each realized cutoff-four profile. -/
theorem gWith_le (A : SimsPaidFourthHeightAtFour P) :
    (gWith (fun G => Nonempty (P.Witness G)) (2^m) : ℝ) ≤ (m+1 : ℝ)*
      2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) := by
  classical
  let X := {G : FiniteGrp.{0} | Nat.card G=2^m ∧ Nonempty (P.Witness G)}
  by_cases hn : X.Nonempty
  case neg =>
    have he : X=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    unfold gWith
    change ((Quotient.mk _ '' X).ncard : ℝ) ≤ _
    rw [he, Set.image_empty, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨G, hG, ⟨W⟩⟩ := hn
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have h₂ := W.second_radix_one_of_binaryFirst A.binaryFirst
  have h₃ := W.radix_one_of_binaryFirst A.binaryFirst (by decide : 1 ≤ 3)
  have hsize : P.layout.layerSize 3=1 := (SimsOuterProfile.Witness.height_eq_size h₃).symm.trans A.third
  have hH := cutoffFour_sum A.binaryFirst h₂
  rw [A.third] at hH
  have hz := A.heightBound
  have hs := A.core
  have hk := A.fourth
  have hmul := Nat.mul_le_mul_left (P.height 4) (show 8*P.coreSize ≤ 5*(m-d) by omega)
  have hmix : 8*((m-d-P.layout.layerSize 2-1)*P.coreSize) ≤ 5*(P.height 4*(m-d)) := by
    rw [show m-d-P.layout.layerSize 2-1=P.height 4 by omega]
    nlinarith only [hmul]
  have hcount := W.fourthRank_gWith_le_of_short_tail (by decide : 3 ≤ 4) A.binaryFirst h₂ hsize hz A.lower A.upper
    hk (by omega) (by omega) A.short (by omega) hmix
  have hr := SimsOuterProfile.Witness.secondRank_le_orderComplement (P := P) (by decide) A.binaryFirst h₂
  exact hcount.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show P.layout.layerSize 2 ≤ m+1 by omega))
    (by positivity))

end SimsPaidFourthHeightAtFour

/-- The short-tail fourth-height count is a special case of the paid profile count. -/
theorem SimsFourthHeightAtFour.gWith_le {P : SimsOuterProfile m d 4} (A : SimsFourthHeightAtFour P) :
    (gWith (fun G => Nonempty (P.Witness G)) (2^m) : ℝ) ≤ (m+1 : ℝ)*
      2^(higmanExponent (m+1)-m-m-((m-d : ℕ) : ℝ)^2/3) :=
  A.toPaid.gWith_le
end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.nearCritical_breadthTwo_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.nearCritical_breadthTwo_cover
