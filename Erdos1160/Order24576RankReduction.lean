module

public import Erdos1160.Order24576BinaryRanks
public import Erdos1160.Order24576MixedSylowCount
import all Erdos1160.Order24576BinaryRanks
import all Erdos1160.Order12288NormalSylowRankCount
import all Erdos1160.Order6144NormalSylow

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The exceptional quotient has five square coordinates and third layer of order eight. -/
def Order8192Exceptional (G : FiniteGrp.{0}) : Prop :=
  Order8192RankFiveThirdLayerEight G ∧
    ¬ ∃ L : FiniteGrp.{0}, Nat.card L = 4096 ∧ Group.rank L + 1 = 5 ∧ HasFrattiniIndexTwoKernel L G

private noncomputable def binaryRankCap (B d : ℕ) : ℕ :=
  if d ≤ 4 then smallRanks d else
    centralFrattiniRankBound 13 d + parentCap d +
      (if d = 5 then smallThirdCap 5 1 + smallThirdCap 5 2 + B else 0) +
      (if d = 6 then smallThirdCap 6 1 else 0)

private theorem rank_classes_le (B : ℕ) (hB : gWith Order8192Exceptional 8192 ≤ B)
    (d : ℕ) (hd : d ≤ 13) :
    gWith (fun G => Group.rank G = d) 8192 ≤ binaryRankCap B d := by
  by_cases h : d ≤ 4
  · rw [binaryRankCap, ite_eq_left h]
    exact small_rank_le d h
  rw [binaryRankCap, ite_eq_right h]
  let C (G : FiniteGrp.{0}) := Group.rank G = d ∧ frattini G ≤ center G
  let V := parentFamily d
  let W (G : FiniteGrp.{0}) := Group.rank G = d ∧ ¬ frattini G ≤ center G ∧ ¬ V G
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![C, V, W]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 8192) (P := fun G => Group.rank G = d) (by
    intro G _ hr
    by_cases hc : frattini G ≤ center G
    · exact ⟨0, hr, hc⟩
    by_cases hv : V G
    · exact ⟨1, hv⟩
    · exact ⟨2, hr, hc, hv⟩)
  rw [Fin.sum_univ_three] at hcover
  have hW (G : FiniteGrp.{0}) (hG : Nat.card G = 8192) (hw : W G) :
      ∃ s, 1 ≤ s ∧ 2 * d + s ≤ 13 ∧ smallThirdFamily d s G := by
    obtain ⟨hr, hc, hv⟩ := hw
    rcases parent_or_large_second_layer G hG hc with hp | ⟨s, hs, hm, ht⟩
    · exact (hv (show parentFamily d G by rw [← hr]; exact hp)).elim
    · exact ⟨s, hs, hr ▸ hm, hr, ht⟩
  have hb : gWith W 8192 ≤ (if d = 5 then smallThirdCap 5 1 + smallThirdCap 5 2 + B else 0) +
      (if d = 6 then smallThirdCap 6 1 else 0) := by
    by_cases h5 : d = 5
    · subst d
      let T : Fin 3 → FiniteGrp.{0} → Prop := ![smallThirdFamily 5 1, smallThirdFamily 5 2, Order8192Exceptional]
      have ht := Higman.gWith_le_sum_of_order_cover T (n := 8192) (P := W) (by
        intro G hG hw
        obtain ⟨s, hs, hm, hp⟩ := hW G hG hw
        rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with h1 | h2 | h3
        · subst s; exact ⟨0, hp⟩
        · subst s; exact ⟨1, hp⟩
        · subst s; exact ⟨2, hp, hw.2.2⟩)
      rw [Fin.sum_univ_three] at ht
      exact ht.trans ((Nat.add_le_add (Nat.add_le_add (small_third_le 5 1 (by decide))
        (small_third_le 5 2 (by decide))) hB).trans_eq (by simp))
    rw [ite_eq_right h5, zero_add]
    by_cases h6 : d = 6
    · subst d
      rw [ite_eq_left rfl]
      exact (Higman.gWith_le_of_order_cover (fun G hG hw => by
        obtain ⟨s, hs, hm, hp⟩ := hW G hG hw
        exact (show s = 1 by omega) ▸ hp)).trans (small_third_le 6 1 (by decide))
    rw [ite_eq_right h6]
    have he : classesWith W 8192 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨G, ⟨hG, hw⟩, rfl⟩
      obtain ⟨s, hs, hm, _⟩ := hW G hG hw
      omega
    simp [gWith, he]
  have hc : gWith C 8192 ≤ centralFrattiniRankBound 13 d := central_frattini_rank_classes_le 13 d hd
  exact hcover.trans ((Nat.add_le_add (Nat.add_le_add hc (parent_count_le d (by omega) hd)) hb).trans_eq
    (by omega))

/-- Bound all order-24576 classes given a cap for the one exceptional binary profile. -/
private theorem order24576_count_le_of_exceptional (M₀ : ℕ)
    (hM : gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24576 ≤ M₀)
    (B : ℕ) (hB : gWith Order8192Exceptional 8192 ≤ B) :
    g 24576 ≤ M₀ +
      ∑ d : Fin 14, (2 ^ d.val + frattiniThreeWeight d.val) * binaryRankCap B d.val := by
  let K (_ : FiniteGrp.{0}) := True
  let N := HasNormalThreeWithComplement K
  let S := HasNormalSylowTwoKernel K
  let M (G : FiniteGrp.{0}) := ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![M, N, S]
  have hc := Higman.gWith_le_sum_of_order_cover F (n := 24576) (P := fun _ => True) (by
    intro G hG _
    by_cases h3 : HasNormalThree G
    · obtain ⟨L, P, hn, hL, hcomp, _⟩ := hasNormalThree_with_complement (a := 13) hG h3
      exact ⟨1, L, P, hn, hL, hcomp, trivial⟩
    by_cases h2 : HasNormalSylowTwo G
    · obtain ⟨P, hn⟩ := h2
      exact ⟨2, P, hn, trivial⟩
    · exact ⟨0, h2, h3⟩)
  have hm : g 24576 ≤ gWith M 24576 + gWith N 24576 + gWith S 24576 := by
    simpa only [Fin.sum_univ_three, g, gWith, and_true] using! hc
  have hN : gWith N 24576 ≤ ∑ d : Fin 14, 2 ^ d.val * binaryRankCap B d.val := by
    apply (normal_three_two_power_classes_le_sum_rank_of_complements 13 K).trans
    apply sum_le_sum
    intro d _
    exact Nat.mul_le_mul_left _ ((Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans
      (rank_classes_le B hB d (by omega)))
  have hS := normal_sylow_two_kernel_le_rank_sum K 13 (binaryRankCap B) (by
    intro d hd
    exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans (rank_classes_le B hB d hd))
  rw [← Fin.sum_univ_eq_sum_range (fun d => frattiniThreeWeight d * binaryRankCap B d) 14] at hS
  calc
    _ ≤ _ := hm
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hM hN) hS
    _ = _ := by simp [add_mul, Finset.sum_add_distrib, Nat.add_assoc]

/-- Separate the normal Sylow class allowance from any bound for mixed Sylow groups. -/
theorem order24576_count_le_of_mixed_and_exceptional (M : ℕ)
    (hm : gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24576 ≤ M)
    (h : gWith Order8192Exceptional 8192 ≤ 2 ^ 140) :
    g 24576 ≤ M + 5241634941015511442420172864448556004629212661 := by
  exact (order24576_count_le_of_exceptional M hm _ h).trans_eq
    (congrArg (M + ·) (by decide +kernel))

end Erdos1160
