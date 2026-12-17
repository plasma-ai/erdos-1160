module

public import Erdos1160.FifteenOrdinarySolvableSubtotal
import Erdos1160.Order21504SolvableCount
import Erdos1160.Order23040SolvableCount
import Erdos1160.Order25600SolvableCount
import Erdos1160.Order27648Count
import Erdos1160.Order30720Count
import Erdos1160.Order32256Solvable

/-! # The complete solvable subtotal for exponent fifteen -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

/-- The supported upper-half orders after paying the carry and certified whole-order rows. -/
noncomputable def fifteenUnpaidCandidateOrders : Finset ℕ :=
  dyadicOpenHalf 13 ∩ (fifteenCandidates \ insert 24576 certifiedFifteenOrders.toFinset)

private noncomputable def unpaidExceptionalSolvableOrders : Finset ℕ := {21504, 23040, 25600, 27648, 30720, 32256}

private def unpaidExceptionalSolvableCap : ℕ → ℕ
  | 21504 => 5349577540670127035253687590742193602560
  | 23040 => 2261115580974048487478947541121551978054234
  | 25600 => 103712560214897884925990200794595459072000
  | 27648 => 63889115101491880115564769649534707957760
  | 30720 => 61196657515844388291980329874178613182464
  | 32256 => 292728865294469525611418931954740141515374
  | _ => 0

private theorem unpaidExceptionalSolvableCap_bounds {n : ℕ} (hn : n ∈ unpaidExceptionalSolvableOrders) :
    dyadicRowWeight 13 n = 2 ∧
      gWith (fun G => Group.IsSolvable G) n ≤ unpaidExceptionalSolvableCap n := by
  simp only [unpaidExceptionalSolvableOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, gWith_order21504_solvable_le⟩
  · exact ⟨by decide +kernel, SeedFifteen.solvable_23040_sylow_le⟩
  · exact ⟨by decide +kernel, Order25600.solvable_le⟩
  · exact ⟨by decide +kernel,
      (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans order27648_count_le⟩
  · exact ⟨by decide +kernel, gWith_order30720_solvable_le⟩
  · exact ⟨by decide +kernel, SeedFifteen.Order32256.solvable32256_le⟩

private theorem exceptional_solvable_subtotal_le :
    (∑ n ∈ unpaidExceptionalSolvableOrders,
      dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) ≤
      5575984713282844586918310921970686186768784 := by
  calc
    _ ≤ ∑ n ∈ unpaidExceptionalSolvableOrders, 2 * unpaidExceptionalSolvableCap n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hw, hc⟩ := unpaidExceptionalSolvableCap_bounds hn
      rw [hw]
      exact Nat.mul_le_mul_left 2 hc
    _ = _ := by norm_num [unpaidExceptionalSolvableOrders, sum_insert, unpaidExceptionalSolvableCap]

/-- All supported solvable rows other than the carry and the six certified orders fit this subtotal. -/
theorem sum_fifteenUnpaidCandidateOrders_solvable_le {s : Finset ℕ}
    (hs : s ⊆ fifteenUnpaidCandidateOrders) :
    (∑ n ∈ s, dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) ≤
      42777946463715207977764818517799671866168929090 := by
  have hc : s ⊆ fifteenCandidates := fun n hn => (mem_sdiff.mp (mem_inter.mp (hs hn)).2).1
  have heq : fifteenExceptionalSolvableOrders \ insert 24576 certifiedFifteenOrders.toFinset =
      unpaidExceptionalSolvableOrders := by
    ext n
    simp only [fifteenExceptionalSolvableOrders, fifteenExceptionalSolvableOrderList,
      certifiedFifteenOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_sdiff, mem_insert, mem_singleton, unpaidExceptionalSolvableOrders]
    omega
  have he : s.filter (fun n => n ∈ fifteenExceptionalSolvableOrders) ⊆ unpaidExceptionalSolvableOrders := by
    intro n hn
    obtain ⟨hn, he⟩ := mem_filter.mp hn
    rw [← heq]
    exact mem_sdiff.mpr ⟨he, (mem_sdiff.mp (mem_inter.mp (hs hn)).2).2⟩
  exact (sum_fifteenCandidateSolvable_le_of_exceptional hc
    ((sum_le_sum_of_subset he).trans exceptional_solvable_subtotal_le)).trans_eq (by decide +kernel)

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.sum_fifteenUnpaidCandidateOrders_solvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.sum_fifteenUnpaidCandidateOrders_solvable_le
