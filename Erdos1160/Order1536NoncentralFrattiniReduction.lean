module

public import Erdos1160.Order1536MiddleRankReduction
public import Erdos1160.NormalSylowTwoCentralSquareComposition

import all Erdos1160.Order1536MiddleRankReduction
import all Erdos1160.RankClassTwoQuotient
import all Erdos1160.RankTwoGroup

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem exponentTwoLayer_top_eq_frattini_of_isPGroup_two {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) : exponentTwoLayer (⊤ : Subgroup P) = frattini P := by
  apply eq_of_index_dvd_index (exponentTwoLayer_top_le_frattini hP)
  rw [index_exponentTwoLayer_top_of_isPGroup hP, index_eq_card, card_frattini_quotient_two_pow_rank hP]

private theorem order512_high_rank_central_frattini (P : FiniteGrp.{0}) (hcard : Nat.card P = 512)
    (hrank : 8 ≤ Group.rank P) : frattini P ≤ center P := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hcard
  have hs := order512_high_rank_has_central_elementary_squares P hcard hrank
  have ht := centralElementarySquares_thirdLayer_eq_bot hs
  rw [← exponentTwoLayer_top_eq_frattini_of_isPGroup_two hp]
  apply commutator_top_right_eq_bot_iff_le_center.mp
  exact le_bot_iff.mp (ht ▸ le_sup_left)

private theorem order512_low_rank_central_frattini (P : FiniteGrp.{0}) (hcard : Nat.card P = 512)
    (hrank : Group.rank P ≤ 1) : frattini P ≤ center P := by
  let : IsCyclic P := order512_low_rank_isCyclic P hcard hrank
  let : CommGroup P := IsCyclic.commGroup
  exact fun _ _ => mem_center_iff.mpr fun _ => mul_comm _ _

/-- A bound for the classes with a central first layer reduces the remaining
normal Sylow two count to middle-rank groups with noncentral Frattini subgroup. -/
theorem normal_sylow_two_order1536_le_noncentral_frattini_add (B : ℕ)
    (hB : gWith (HasNormalSylowTwoKernel (fun P =>
      exponentTwoLayer (⊤ : Subgroup P) ≤ center P)) 1536 ≤ B) :
    gWith HasNormalSylowTwo 1536 ≤ B + gWith (HasNormalSylowTwoKernel (fun P =>
      (2 ≤ Group.rank P ∧ Group.rank P ≤ 7) ∧ ¬ frattini P ≤ center P)) 1536 := by
  let Central := HasNormalSylowTwoKernel (fun P => exponentTwoLayer (⊤ : Subgroup P) ≤ center P)
  let Middle := HasNormalSylowTwoKernel (fun P =>
    (2 ≤ Group.rank P ∧ Group.rank P ≤ 7) ∧ ¬ frattini P ≤ center P)
  let C := classesWith Central 1536
  let M := classesWith Middle 1536
  have hcover : classesWith HasNormalSylowTwo 1536 ⊆ C ∪ M := by
    rintro _ ⟨G, ⟨hG, P, hn⟩, rfl⟩
    let Q := FiniteGrp.of P
    have hcard : Nat.card Q = 512 := (sylow_two_order_and_index_of_card_three_mul P (a := 9) hG).1
    have hp : IsPGroup 2 Q := IsPGroup.of_card (n := 9) hcard
    by_cases hc : frattini Q ≤ center Q
    · exact Or.inl ⟨G, ⟨hG, P, hn, (exponentTwoLayer_top_le_frattini hp).trans hc⟩, rfl⟩
    · have hlo : 2 ≤ Group.rank Q := by
        by_contra! hr
        exact hc (order512_low_rank_central_frattini Q hcard (by omega))
      have hhi : Group.rank Q ≤ 7 := by
        by_contra! hr
        exact hc (order512_high_rank_central_frattini Q hcard hr)
      exact Or.inr ⟨G, ⟨hG, P, hn, ⟨hlo, hhi⟩, hc⟩, rfl⟩
  calc
    _ ≤ (C ∪ M).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ C.ncard + M.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add_right hB _

/-- At order 1536 the central Frattini family has a fixed absolute allowance. -/
theorem normal_sylow_two_order1536_le_noncentral_frattini_budget :
    gWith HasNormalSylowTwo 1536 ≤ 4689236421267 + gWith (HasNormalSylowTwoKernel (fun P =>
      (2 ≤ Group.rank P ∧ Group.rank P ≤ 7) ∧ ¬ frattini P ≤ center P)) 1536 :=
  normal_sylow_two_order1536_le_noncentral_frattini_add 4689236421267
    normal_sylow_two_central_firstLayer_order_1536_le

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_le_noncentral_frattini_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_le_noncentral_frattini_add

/-- info: 'Erdos1160.normal_sylow_two_order1536_le_noncentral_frattini_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_le_noncentral_frattini_budget
