module

public import Erdos1160.ProperSimpleFactorAut0
public import Erdos1160.ProperSimpleFactorAut1
public import Erdos1160.ProperSimpleFactorAut2
public import Erdos1160.ProperSimpleFactorAut3
public import Erdos1160.ProperSimpleFactorAut4
public import Erdos1160.ProperSimpleFactorAut5
public import Erdos1160.ProperSimpleFactorAut6
public import Erdos1160.SingleSimpleSocleFullTerm
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.Order2700SimpleDivisors

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properSimpleDivisors (n : ℕ) : Finset ℕ := properSimpleFactorOrders.filter (· ∣ n)

def properSimpleSubtotal (n : ℕ) : ℕ :=
  ∑ d ∈ properSimpleDivisors n, properSimpleFactorCap d *
    (properSimpleAutCap d / d) ^ (n / d).primeFactorsList.length

theorem properSimpleAutCap_sound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hna : ¬ IsMulCommutative H) (hm : Nat.card H ∈ properSimpleFactorOrders) :
    Nat.card (MulAut H) ≤ properSimpleAutCap (Nat.card H) := by
  have hh : ∀ s ∈ properSimpleFactorOrders, s ∈ properAutOrders0 ∨ s ∈ properAutOrders1 ∨ s ∈ properAutOrders2 ∨ s ∈ properAutOrders3 ∨ s ∈ properAutOrders4 ∨ s ∈ properAutOrders5 ∨ s ∈ properAutOrders6 := by decide +kernel
  rcases hh _ hm with h | h | h | h | h | h | h
  · exact properSimpleAutCap0_sound H hi hna h
  · exact properSimpleAutCap1_sound H hi hna h
  · exact properSimpleAutCap2_sound H hi hna h
  · exact properSimpleAutCap3_sound H hi hna h
  · exact properSimpleAutCap4_sound H hi hna h
  · exact properSimpleAutCap5_sound H hi hna h
  · exact properSimpleAutCap6_sound H hi hna h

abbrev coversProperSimpleOrders (n : ℕ) :=
  ∀ d ∈ socleFactoredDivisors n, d ≠ n → d ∈ properSimpleFactorOrders ∨ d = 900 ∨ d = 2700 ∨
    (d.primeFactors.card ≤ 2 ∨ (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, d ∣ a) ∨
      ∃ p ∈ d.primeFactors, failedSylowTest d p (d.primeFactorsList.count p))

theorem radical_free_le_simple_add_factor_subtotal {n : ℕ} (hn : 1 < n) (hcover : coversProperSimpleOrders n)
    (hfresh : n ∉ properSimpleDivisors n)
    (hpair : ∀ a ∈ insert n (properSimpleDivisors n), ∀ b ∈ insert n (properSimpleDivisors n), ¬ a * b ∣ n) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ gWith (fun G => IsSimpleGroup G) n + properSimpleSubtotal n := by
  apply radical_free_le_simple_add_proper_socle_cost hn (properSimpleDivisors n)
    properSimpleAutCap properSimpleFactorCap hfresh _ hpair
    (fun H hi hna hm => properSimpleAutCap_sound H hi hna (mem_filter.mp hm).1)
    (fun _ hm => properSimpleFactorCap_sound (mem_filter.mp hm).1) le_rfl
  intro H hi hns hd
  let : IsSimpleGroup H := hi
  by_cases he : Nat.card H = n
  · exact Or.inl he
  apply Or.inr
  refine mem_filter.mpr ⟨?_, hd⟩
  rcases hcover _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, by omega⟩) he with h | h | h | h
  · exact h
  · rw [card_eq_sixty_of_simple_dvd_2700 H hns (h ▸ (by decide : 900 ∣ 2700))]
    decide
  · rw [card_eq_sixty_of_simple_dvd_2700 H hns (h ▸ (by decide : 2700 ∣ 2700))]
    decide
  · exact (impossibleProper_sound h (sylowNecessary_of_simple H hns)).elim

end Erdos1160.SeedThirteen
