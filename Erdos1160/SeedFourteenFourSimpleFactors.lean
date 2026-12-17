module

public import Erdos1160.MarkedSylowAutomorphismCount
public import Erdos1160.SeedFourteenSingleSocleLiftCount
import all Erdos1160.SeedFourteenProperCatalogue
import Erdos1160.PrimeOrderGeneratorCensus
import Erdos1160.Order5040SimpleCount
import Erdos1160.Order7200SimpleCount
import Erdos1160.IndexFiveMarkedSimpleCounts

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private abbrev extraOrders : Finset ℕ := {4800,5040,5400,7200}

private noncomputable def markedAut (s : ℕ) :=
  if s = 5040 then 720 ^ 4 else if s ∈ extraOrders then (s / 25) * 625 * s ^ 2 else catalogueAut s

private noncomputable def markedCap (s : ℕ) :=
  if s = 5040 then 6085711561766702874886144 else
  if s = 5400 then 63031187037886616740294656 else
  if s ∈ extraOrders then 25141503019537458118656 else catalogueCap s

private theorem markedAut_sound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hna : ¬ IsMulCommutative H)
    (hm : Nat.card H ∈ catalogueOrders ∪ extraOrders) : Nat.card (MulAut H) ≤ markedAut (Nat.card H) := by
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = 5040
  · have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    rw [he,markedAut,ite_eq_left rfl]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 720) (r := 4) (M := 120)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  rw [markedAut,ite_eq_right he]
  by_cases hm' : Nat.card H ∈ extraOrders
  · rw [ite_eq_left hm']
    have hrow {n k : ℕ} (hn : Nat.card H = n) (hh : n = 5^2*k) (hk : ¬ 5 ∣ k) (h5 : 5 ∣ n)
        (ht : ∀ d ∈ socleFactoredDivisors n, 25 ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) →
          d < 625) :
        Nat.card (MulAut H) ≤ (n / 25) * 625 * n ^ 2 := by
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      apply card_mulAut_le_sylow_two_generators (p := 5) (q := 5) (a := 2) (by decide) (by decide) h5 hn
      · intro P
        exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := k) (hn.trans hh) hk).1
      · rwa [← socleFactoredDivisors_eq]
    simp only [extraOrders,mem_insert,mem_singleton] at hm'
    rcases hm' with h | h | h | h
    · rw [h]; exact hrow (k := 192) h (by decide) (by decide) (by decide) (by decide +kernel)
    · contradiction
    · rw [h]; exact hrow (k := 216) h (by decide) (by decide) (by decide) (by decide +kernel)
    · rw [h]; exact hrow (k := 288) h (by decide) (by decide) (by decide) (by decide +kernel)
  · rw [ite_eq_right hm']
    exact catalogueAut_le H hi hna ((mem_union.mp hm).resolve_right hm')

private theorem markedCap_sound {s : ℕ} (h : s ∈ catalogueOrders ∪ extraOrders) :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ markedCap s := by
  by_cases he : s ∈ extraOrders
  · simp only [extraOrders,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order4800_simple_le
    · exact gWith_order5040_nonabelian_simple_le
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order5400_simple_le
    · exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order7200_simple_le
  · have hh := catalogueCap_le ((mem_union.mp h).resolve_right he)
    have h1 : s ≠ 5040 := fun h => he (h ▸ (by decide : 5040 ∈ extraOrders))
    have h2 : s ≠ 5400 := fun h => he (h ▸ (by decide : 5400 ∈ extraOrders))
    simpa only [markedCap,ite_eq_right h1,ite_eq_right h2,ite_eq_right he] using hh

end Erdos1160.SeedFourteen
