module

public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import Erdos1160.Order4200MarkedSylow
import Erdos1160.Order6300SimpleCount
import Erdos1160.SimplePrimeGenerationRank
import Erdos1160.DihedralBinaryKernelCount

public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private theorem aut_four (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (hd : 7 ∣ Nat.card H) (ht : Nat.card H < 7 ^ 5) :
    Nat.card (MulAut H) ≤ Nat.card H ^ 4 := by
  have hr := prime_pow_rank_le_card_of_simple Nat.prime_seven hd
  have hk : Group.rank H ≤ 4 := by
    by_contra! hgt
    have h5 := (Nat.pow_le_pow_right (by decide : 0 < 7) (show 5 ≤ Group.rank H by omega)).trans hr
    omega
  exact (card_mulAut_le_card_pow_rank H).trans (Nat.pow_le_pow_right Nat.card_pos hk)

theorem proper_le_12600 : gWith (fun G => ¬ Group.IsSolvable G) 12600 ≤
    gWith (fun G => IsSimpleGroup G) 12600 + 187256738552027549247248991057591 := by
  let S : Finset ℕ := {60,168,360,504,2100,2520,4200,6300}
  let A (k : ℕ) := if k = 4200 ∨ k = 6300 then k ^ 4 else catalogueAut k
  let C (k : ℕ) := if k = 4200 then 795745067024793600 else if k = 6300 then 748650358271961417600 else catalogueCap k
  have hSingle : gWith (fun G => ¬ Group.IsSolvable G) 12600 ≤ gWith HasSimpleRadicalSocle 12600 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hns
    rcases terminal_cases hG (by decide : 12600 ≤ 16384) hns with h | h | ⟨_, hd, h1, _, _⟩
    · exact h
    · exact (by decide : ¬ 10080 ∣ 12600) (hG ▸ mixed_order_dvd h) |>.elim
    · exact (by decide : ¬ 3600 ∣ 12600) (h1.trans hd) |>.elim
  apply hSingle.trans
  apply (single_radical_socle_lift_bound (n := 12600) (fuel := 8) (by decide) S A C ?_ ?_ ?_ (by decide +kernel)).trans
  · exact Nat.add_le_add_left (by decide +kernel : singleSocleLiftCharge S 12600 8 A C ≤ 187256738552027549247248991057591) _
  · intro H hi hns hd
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors 12600, m = 12600 ∨ m ∈ S ∨ extraExcluded m := by decide +kernel
    exact (ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩)).imp_right
      fun hh => hh.resolve_right (extraExcluded_false H hns)
  · intro H hi hna hm
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 4200 ∨ Nat.card H = 6300
    · have hd : 7 ∣ Nat.card H := by rcases he with h | h <;> rw [h] <;> decide
      have ht : Nat.card H < 7 ^ 5 := by rcases he with h | h <;> rw [h] <;> decide
      simpa [A,he] using aut_four H hd ht
    · have hs : ∀ k ∈ S, ¬ (k = 4200 ∨ k = 6300) → k ∈ catalogueOrders := by decide +kernel
      simpa [A,he] using catalogueAut_le H hi hna (hs _ hm he)
  · intro k hk
    by_cases ha : k = 4200
    · subst k
      exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order4200_simple_le
    by_cases hb : k = 6300
    · subst k
      exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order6300_simple_le
    have hs : ∀ k ∈ S, k ≠ 4200 → k ≠ 6300 → k ∈ catalogueOrders := by decide +kernel
    simpa [C,ha,hb] using catalogueCap_le (hs _ hk ha hb)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.proper_le_12600' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.proper_le_12600
