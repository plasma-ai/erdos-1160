module

public import Erdos1160.Order2520MaximalLargeFive
public import Erdos1160.Order2520SmallerMaximalCover
public import Erdos1160.Order2520NonsolvableResidual
import all Erdos1160.OddExtensionFibers
import Mathlib.Data.Fin.VecNotation

/-!
# The residual nonsolvable class count at order 2520
-/

@[expose] public section

open Subgroup Finset

namespace Erdos1160.Order2520

private def families : Fin 3 → FiniteGrp.{0} → Prop :=
  ![NonmaximalSeven, MaximalSmallFive, MaximalLargeFive]

private theorem cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2520) (h : Order2520SimpleWithoutIndexSeven G) :
    ∃ i : Fin 3, families i G := by
  let : IsSimpleGroup G := h.1
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  let N := normalizer (P : Set G)
  obtain ⟨h7,h5⟩ := seven_count G hG
  by_cases hmax : IsCoatom N
  · rcases h5 with ha | hb
    · exact ⟨1,h.1,ha,P,hmax⟩
    · exact ⟨2,h,hb,P,hmax⟩
  · have hN : N ≠ ⊤ := by
      have hi : N.index = 120 := P.card_eq_index_normalizer.symm.trans h7
      intro he
      simp [he] at hi
    have he : ¬ ∀ M : Subgroup G, N < M → M = ⊤ := fun hm => hmax ⟨hN,hm⟩
    push Not at he
    obtain ⟨M,hlt,hM⟩ := he
    exact ⟨0,h.1,P,M,hlt,hM⟩

theorem gWith_simple_without_index_seven_le :
    gWith Order2520SimpleWithoutIndexSeven 2520 ≤ 45115325229268565376 := by
  have h := gWith_le_sum_of_cover Order2520SimpleWithoutIndexSeven families 2520 cover
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change gWith Order2520SimpleWithoutIndexSeven 2520 ≤ gWith NonmaximalSeven 2520 +
    (gWith MaximalSmallFive 2520 + gWith MaximalLargeFive 2520) at h
  exact h.trans ((Nat.add_le_add gWith_nonmaximal_seven_le
    (Nat.add_le_add gWith_maximal_small_five_le gWith_maximal_large_five_unconditional)).trans_eq (by decide))

theorem gWith_order2520_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 2520 ≤ 45115325229837292975 :=
  gWith_order2520_nonsolvable_le_simple_residual.trans ((Nat.add_le_add_left
    gWith_simple_without_index_seven_le 568727599).trans_eq (by decide))

end Erdos1160.Order2520
