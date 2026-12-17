module

public import Erdos1160.Order32256SimpleCount
public import Erdos1160.Order16128NonsolvableCount
import all Erdos1160.Order16128NonsolvableCount
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SingleSimpleSocleFullTerm
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order3780SimpleDivisors

@[expose] public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem order32256_radical_free_le :
    gWith (fun G => solvableRadical G = ⊥) 32256 ≤ 69119881947978319738888130805447788904897231 := by
  let S : Finset ℕ := {168,336,504,1008,1344,2016,2688,4032,8064}
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 32256) : Nat.card H = 32256 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors 32256, m = 32256 ∨ m ∈ S ∨ m = 16128 ∨
        (m ≠ 60 ∧ m ∣ 3780) ∨ (∃ u ∈ Finset.range 10, m = 2^u*21 ∧ u ≠ 3 ∧ u ≠ 4) ∨
        m ∣ 4608 ∨ m ∣ 3584 ∨ m ∣ 63 := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq 32256 ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩) with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (not_isSimpleGroup_of_order16128 H h hi).elim
    · exact (h.1 (card_eq_sixty_of_simple_dvd_3780 H hs h.2)).elim
    · obtain ⟨u,_,he,h3,h4⟩ := h
      exact ((simple_odd_twenty_one_exponent H he hs).elim h3 h4).elim
    all_goals
      exact (hs (isSolvable_of_primeFactors_card_le_two H
        ((card_le_card (Nat.primeFactors_mono h (by decide))).trans (by decide +kernel)))).elim
  have hS : ∀ s ∈ S, s = 8064 ∨ s ∈ catalogueOrders := by decide +kernel
  have haut (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hna : ¬ IsMulCommutative H)
      (hs : Nat.card H ∈ S) : Nat.card (MulAut H) ≤ order16128Aut (Nat.card H) := by
    let : IsSimpleGroup H := hi
    by_cases he : Nat.card H = 8064
    · have hns : ¬ Group.IsSolvable H := fun h => hna (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h))
      simp only [order16128Aut, he]
      apply card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 1152) (r := 4) (M := 288)
        (by decide) (by decide) (by decide) (by decide) _ _ H he hns
      · rw [← socleFactoredDivisors_eq]
        decide +kernel
      · rw [← socleFactoredDivisors_eq]
        decide +kernel
    · simpa [order16128Aut, he] using catalogueAut_le H hi hna ((hS _ hs).resolve_left he)
  have hcap (s : ℕ) (hs : s ∈ S) :
      gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ order16128Cap s := by
    by_cases he : s = 8064
    · subst s
      exact (Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans gWith_order8064_simple_le
    · simpa [order16128Cap, he] using catalogueCap_le ((hS _ hs).resolve_left he)
  have h := radical_free_le_simple_add_proper_socle_cost (by decide : 1 < 32256) S order16128Aut order16128Cap
    (by decide +kernel) hc (by decide +kernel) haut hcap gWith_order32256_simple_le
  exact h.trans (by decide +kernel)

end Erdos1160.SeedFourteen
