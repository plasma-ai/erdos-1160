module

public import Erdos1160.Order6144NormalSylow
public import Erdos1160.Order6144MixedSylow
import Erdos1160.Order1024ClassBound
import Erdos1160.Order6144DihedralLangCount

/-!
# The order-6144 count outside the normal Sylow middle ranks
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The uncounted Sylow two-subgroups have generator ranks five through
eight and noncentral Frattini subgroup. -/
noncomputable def order6144NormalRemainder : ℕ :=
  ∑ d ∈ range 12, (2 ^ d + frattiniThreeWeight d) *
    gWith (fun P => ¬ Order2048CoveredNormalKernel P ∧ Group.rank P = d) 2048

private theorem order6144_nonnormal_sylow_le :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 6144 ≤
      60725669588908428516515840 := by
  apply gWith_order6144_mixed_sylow_le_dihedral.trans
  have h5 : gWith (fun P => Group.rank P = 5) 1024 ≤ 2 ^ 60 :=
    (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 1024)).trans
      order1024_classes_le_two_pow60
  have hD := gWith_order6144_dihedral_le _ _ order1024_rank_four_le_71603384066506752 h5
  exact (Nat.add_le_add_left hD _).trans_eq (by decide)

private theorem order6144_normal_remainder_le :
    gWith (fun G => HasNormalThreeWithComplement (fun P => ¬ Order2048CoveredNormalKernel P) G ∨
      HasNormalSylowTwoKernel (fun P => ¬ Order2048CoveredNormalKernel P) G) 6144 ≤
        order6144NormalRemainder := by
  let P := HasNormalThreeWithComplement (fun P => ¬ Order2048CoveredNormalKernel P)
  let Q := HasNormalSylowTwoKernel (fun P => ¬ Order2048CoveredNormalKernel P)
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![P, Q]
  let B (d : ℕ) := gWith (fun P => ¬ Order2048CoveredNormalKernel P ∧ Group.rank P = d) 2048
  have hcover : gWith (fun G => P G ∨ Q G) 6144 ≤ gWith P 6144 + gWith Q 6144 := by
    have h := Higman.gWith_le_sum_of_order_cover F (n := 6144)
      (P := fun G => P G ∨ Q G) (by
        rintro _ _ (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩)
    simpa only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hP : gWith P 6144 ≤ ∑ d ∈ range 12, 2 ^ d * B d := by
    have h := normal_three_two_power_classes_le_sum_rank_of_complements 11
      (fun P => ¬ Order2048CoveredNormalKernel P)
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [P, B, and_comm, show (3 : ℕ) * 2 ^ 11 = 6144 by decide,
      show (2 : ℕ) ^ 11 = 2048 by decide] using h
  have hQ : gWith Q 6144 ≤ ∑ d ∈ range 12, frattiniThreeWeight d * B d :=
    normal_sylow_two_kernel_le_rank_sum (fun P => ¬ Order2048CoveredNormalKernel P) 11 B
      (fun _ _ => le_rfl)
  exact hcover.trans ((Nat.add_le_add hP hQ).trans_eq (by
    unfold order6144NormalRemainder
    simp only [B, Nat.add_mul, sum_add_distrib]))

/-- Only the normal Sylow families over the four middle noncentral ranks
can exceed the checked subtotal at order 6144. -/
theorem order6144_count_le :
    g 6144 ≤ 1710725669588908428516515840 + order6144NormalRemainder := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun G => HasNormalThreeWithComplement Order2048CoveredNormalKernel G ∨
        HasNormalSylowTwoKernel Order2048CoveredNormalKernel G,
      fun G => HasNormalThreeWithComplement (fun P => ¬ Order2048CoveredNormalKernel P) G ∨
        HasNormalSylowTwoKernel (fun P => ¬ Order2048CoveredNormalKernel P) G,
      fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 6144) (P := fun _ => True) (by
    intro G hG _
    by_cases h3 : HasNormalThree G
    · obtain ⟨N, P, hN, hcard, hcomp, _⟩ := hasNormalThree_with_complement (a := 11) hG h3
      by_cases hP : Order2048CoveredNormalKernel (FiniteGrp.of P)
      · exact ⟨0, Or.inl ⟨N, P, hN, hcard, hcomp, hP⟩⟩
      · exact ⟨1, Or.inl ⟨N, P, hN, hcard, hcomp, hP⟩⟩
    by_cases h2 : HasNormalSylowTwo G
    · obtain ⟨P, hP⟩ := h2
      by_cases hc : Order2048CoveredNormalKernel (FiniteGrp.of P)
      · exact ⟨0, Or.inr ⟨P, hP, hc⟩⟩
      · exact ⟨1, Or.inr ⟨P, hP, hc⟩⟩
    exact ⟨2, h2, h3⟩)
  have hcover : g 6144 ≤ gWith (F 0) 6144 + gWith (F 1) 6144 + gWith (F 2) 6144 := by
    simpa only [g, gWith, and_true, Fin.sum_univ_three, add_assoc] using h
  have hknown := gWith_order6144_normal_sylow_covered_le
  have hrem := order6144_normal_remainder_le
  have hmixed := order6144_nonnormal_sylow_le
  exact hcover.trans ((Nat.add_le_add (Nat.add_le_add hknown hrem) hmixed).trans_eq (by omega))

end Erdos1160

/-- info: 'Erdos1160.order6144_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order6144_count_le
