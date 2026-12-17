module

public import Erdos1160.ClassTwoKernelRankCount
public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.RankKernelCount

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The action allowance provided by the Frattini quotient at generator rank `d`. -/
def frattiniThreeWeight (d : ℕ) : ℕ :=
  (3 ^ (d / 2 + (d / 2).factorial.factorization 3) + 1) / 2

/-- Sum split extension bounds over the ranks of the possible Sylow two-subgroups. -/
theorem normal_sylow_two_kernel_le_rank_sum (K : FiniteGrp.{0} → Prop) (a : ℕ)
    (B : ℕ → ℕ)
    (hB : ∀ d ≤ a, gWith (fun P => K P ∧ Group.rank P = d) (2 ^ a) ≤ B d) :
    gWith (HasNormalSylowTwoKernel K) (3 * 2 ^ a) ≤
      ∑ d ∈ range (a + 1), frattiniThreeWeight d * B d := by
  classical
  let K' (d : ℕ) (P : FiniteGrp.{0}) := K P ∧ Group.rank P = d
  let S (d : ℕ) := classesWith (HasNormalSylowTwoKernel (K' d)) (3 * 2 ^ a)
  let F (d : ℕ) := (classesWith_finite (HasNormalSylowTwoKernel (K' d)) (3 * 2 ^ a)).toFinset
  have hF (d : ℕ) : (↑(F d) : Set _) = S d := Set.Finite.coe_toFinset _
  have hcover : classesWith (HasNormalSylowTwoKernel K) (3 * 2 ^ a) ⊆
      (↑((range (a + 1)).biUnion F) : Set _) := by
    rintro _ ⟨G, ⟨hG, P, hPn, hPc⟩, rfl⟩
    let d := Group.rank P
    have hP := (sylow_two_order_and_index_of_card_three_mul P hG).1
    have hdvd := (frattini P).card_quotient_dvd_card
    rw [card_frattini_quotient_two_pow_rank (IsPGroup.of_card hP), hP] at hdvd
    have hd : d ≤ a := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdvd
    refine mem_coe.mpr (mem_biUnion.mpr ⟨d, mem_range.mpr (by omega), ?_⟩)
    change cls G ∈ (↑(F d) : Set _)
    rw [hF]
    exact ⟨G, ⟨hG, P, hPn, hPc, rfl⟩, rfl⟩
  calc
    _ ≤ (↑((range (a + 1)).biUnion F) : Set _).ncard :=
      Set.ncard_le_ncard hcover (Finset.finite_toSet _)
    _ ≤ ∑ d ∈ range (a + 1), #(F d) := by rw [Set.ncard_coe_finset]; exact card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hkernel := hB d (Nat.le_of_lt_succ (mem_range.mp hd))
      have haction := normal_sylow_two_kernel_classes_le_of_frattini (K' d) a (frattiniThreeWeight d)
        (fun P _ hP => by rw [hP.2, factorization_glCard_three]; rfl)
      rw [← Set.ncard_coe_finset, hF]
      exact haction.trans (Nat.mul_le_mul_left _ hkernel)

/-- Split extensions by a cyclic group of order three over central elementary
square kernels, using a separate action weight for each rank. -/
theorem normal_sylow_two_class_two_le_rank_sum (a : ℕ) :
    gWith (HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P)) (3 * 2 ^ a) ≤
      ∑ d ∈ range (a + 1), frattiniThreeWeight d * classTwoKernelRankBound d (a - d) := by
  apply normal_sylow_two_kernel_le_rank_sum
  intro d hd
  have h := central_elementary_square_count_rank_le d (a - d)
  simpa only [Nat.add_sub_of_le hd] using h

/-- Count all split extensions using the unrestricted relation-kernel bound at each rank. -/
theorem normal_sylow_two_le_relation_rank_sum (a : ℕ) :
    gWith HasNormalSylowTwo (3 * 2 ^ a) ≤
      ∑ d ∈ range (a + 1), frattiniThreeWeight d *
        (4 ^ (a - d) * 2 ^ ((d + 1).choose 2 * (a - d) + d * ((a - d) ^ 2 - (a - d)) / 2)) := by
  have hnormal : HasNormalSylowTwoKernel (fun _ => True) = HasNormalSylowTwo := by
    funext G
    simp [HasNormalSylowTwoKernel, HasNormalSylowTwo]
  rw [← hnormal]
  apply normal_sylow_two_kernel_le_rank_sum
  intro d hd
  have h := rank_two_group_classes_le d (a - d)
  simpa only [Nat.add_sub_of_le hd, true_and] using h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
/-- At order 1536 the rank-stratified class-two branch uses fewer than `2^42` classes. -/
theorem normal_sylow_two_class_two_order_1536_le_rank_budget :
    gWith (HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P)) 1536 ≤
      3058978654180 :=
  (normal_sylow_two_class_two_le_rank_sum 9).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_class_two_order_1536_le_rank_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_class_two_order_1536_le_rank_budget
