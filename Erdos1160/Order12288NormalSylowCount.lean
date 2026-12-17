module

public import Erdos1160.Order12288NormalSylowRankFive

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- Every order-12288 group having a normal Sylow subgroup belongs to one of the three counted families. -/
theorem order12288_normal_sylow_le :
    gWith (fun G => HasNormalThree G ∨ HasNormalSylowTwo G) 12288 ≤
      731471986697721940277116833451999232 := by
  let K : Fin 3 → FiniteGrp.{0} → Prop :=
    ![Order4096CoveredNormalKernel, fun P => Group.rank P = 4, Order4096NoncentralRankFive]
  have hK (P : FiniteGrp.{0}) : ∃ i, K i P := by
    by_cases hc : Order4096CoveredNormalKernel P
    · exact ⟨0, hc⟩
    by_cases h4 : Group.rank P = 4
    · exact ⟨1, h4⟩
    have hn : ¬ frattini P ≤ center P := fun h => hc (Or.inr h)
    have hd : ¬ (Group.rank P ≤ 3 ∨ 6 ≤ Group.rank P) := fun h => hc (Or.inl h)
    exact ⟨2, (show Group.rank P = 5 by omega), hn⟩
  let N (i : Fin 3) := HasNormalThreeWithComplement (K i)
  let S (i : Fin 3) := HasNormalSylowTwoKernel (K i)
  let F (i : Fin 3) (G : FiniteGrp.{0}) := N i G ∨ S i G
  have h := Higman.gWith_le_sum_of_order_cover F (n := 12288) (P := fun G => HasNormalThree G ∨ HasNormalSylowTwo G) (by
    rintro G hG (h3 | h2)
    · obtain ⟨L, P, hn, hL, hcomp, _⟩ := hasNormalThree_with_complement (a := 12) hG h3
      obtain ⟨i, hi⟩ := hK (FiniteGrp.of P)
      exact ⟨i, Or.inl ⟨L, P, hn, hL, hcomp, hi⟩⟩
    · obtain ⟨P, hn⟩ := h2
      obtain ⟨i, hi⟩ := hK (FiniteGrp.of P)
      exact ⟨i, Or.inr ⟨P, hn, hi⟩⟩)
  have he (i : Fin 3) : gWith (F i) 12288 ≤ gWith (N i) 12288 + gWith (S i) 12288 := by
    let A : Fin 2 → FiniteGrp.{0} → Prop := ![N i, S i]
    have ha := Higman.gWith_le_sum_of_order_cover A (n := 12288) (P := F i) (by
      rintro G _ (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
    simpa only [A, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using ha
  have hsum := h.trans (sum_le_sum (fun i _ => he i))
  rw [Fin.sum_univ_three] at hsum
  exact hsum.trans ((Nat.add_le_add
    (Nat.add_le_add order12288_normal_sylow_covered_le order12288_normal_sylow_rank_four_le)
    order12288_normal_sylow_noncentral_rank_five_le).trans_eq (by decide))

end Erdos1160

/-- info: 'Erdos1160.order12288_normal_sylow_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order12288_normal_sylow_le
