module

public import Erdos1160.HigmanNoncentralThirdLayerFourProfiles
public import Erdos1160.HigmanNoncentralThirdLayerFourElementaryRankTwoProfile

import Erdos1160.NoncentralElementaryThirdLayerFourRank
import Erdos1160.BinaryAlternatingRank

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The scalar commutator pairing for the quotient by the fourth layer. -/
def NoncentralFourPairing {G : Type*} [Group G]
    (p : ThirdLayer G →* Multiplicative (ZMod 2))
    (c : SecondSpace G →ₗ[ZMod 2] FirstSpace G →ₗ[ZMod 2] ZMod 2) : Prop :=
  (∀ u : ThirdLayer G, p u = 1 ↔ (u : G) ∈ FourthLayer G) ∧
  (∀ (u : SecondLayer G) (x : G),
    c (secondClass u) (firstClass x) = (p (mixedCommutator x u)).toAdd) ∧
  ∀ x y z : G, c (secondClass (secondCommutator y z)) (firstClass x) +
    c (secondClass (secondCommutator z x)) (firstClass y) +
    c (secondClass (secondCommutator x y)) (firstClass z) = 0

/-- The noncentral order-four profile with a quotient pairing of rank at least three. -/
def HasNoncentralThirdLayerOrderFourHighRank (G : FiniteGrp.{0}) : Prop :=
  Nat.card (ThirdLayer G) = 4 ∧ ¬ ThirdLayer G ≤ center G ∧
    ∃ (p : ThirdLayer G →* Multiplicative (ZMod 2))
      (c : SecondSpace G →ₗ[ZMod 2] FirstSpace G →ₗ[ZMod 2] ZMod 2),
      NoncentralFourPairing p c ∧ 3 ≤ Module.finrank (ZMod 2) c.flip.range

/-- The quotient-pairing rank exhausts the elementary case, and the other
noncentral order-four third layers are cyclic. -/
theorem noncentralThirdLayerOrderFour_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralThirdLayerOrderFour G) :
    HasNoncentralThirdLayerOrderFourHighRank G ∨
      HasNoncentralElementaryThirdLayerOrderFourRankTwo G ∨
      (Nat.card (ThirdLayer G) = 4 ∧ ¬ ThirdLayer G ≤ Subgroup.center G ∧ IsCyclic (ThirdLayer G)) := by
  obtain h₂ | hcyc := noncentralThirdLayerOrderFour_elementary_or_cyclic h
  · obtain ⟨hK, hnc⟩ := h
    let hpG : IsPGroup 2 G := IsPGroup.of_card hG
    obtain ⟨p, c, _, hp, _, hc, _, hj, _⟩ := exists_noncentralFour_projected_relations hpG hK hnc
    by_cases hr : 3 ≤ Module.finrank (ZMod 2) c.flip.range
    · exact Or.inl ⟨hK, hnc, p, c, ⟨hp, hc, hj⟩, hr⟩
    · obtain ⟨e, B, hmem, hAlt, hne, hB⟩ :=
        exists_nonzero_secondLayer_alternatingForm_of_noncentral_elementary_four hpG hK hnc h₂
      let _ : Finite (SecondSpace G) := finite_exponentTwoLayerSpace (SecondLayer G)
      let _ : Module.Finite (ZMod 2) (SecondSpace G) := Module.Finite.of_finite
      have hB₂ := two_le_finrank_range_of_binary_alternating_ne_zero B hAlt hne
      have hzero (u : SecondLayer G) (x : G) :
          c (secondClass u) (firstClass x) = 0 ↔ (mixedCommutator x u : G) ∈ FourthLayer G := by
        rw [hc, ← hp]
        constructor
        · intro h
          exact Multiplicative.toAdd.injective (show (p (mixedCommutator x u)).toAdd =
            (1 : Multiplicative (ZMod 2)).toAdd from h)
        · exact congrArg Multiplicative.toAdd
      have hRank := rank_mixed_pairing_eq_rank_secondLayer_form_of_noncentral_elementary_four
        hpG hK hnc h₂ e B hmem hB c hzero
      have hBUp : Module.finrank (ZMod 2) B.range ≤ 2 := by
        rw [← hRank]
        exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hr)
      exact Or.inr (Or.inl ⟨hK, hnc, h₂, e, B, hmem, hAlt, hB, hBUp.antisymm hB₂⟩)
  · exact Or.inr (Or.inr ⟨h.1, h.2, hcyc⟩)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralThirdLayerOrderFour_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralThirdLayerOrderFour_cover
