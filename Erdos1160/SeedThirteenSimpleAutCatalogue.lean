module

public import Erdos1160.SimpleSylowAutomorphismOrder
public import Erdos1160.SeedThirteenSingleSixtyRows
import Erdos1160.Order2880SimpleAutomorphisms
import Erdos1160.OrderThreeHundredSixtySimpleSylow
import Erdos1160.OrderFiveHundredFourSimpleTwo
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order3300RadicalQuotients

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def simpleSocleOrders : Finset ℕ := [60, 168, 336, 360, 504, 612, 660, 1092, 1224, 1320, 2184, 2280, 2448, 3480].toFinset

def simpleAutMultiple : ℕ → ℕ
  | 60 => 120
  | 168 => 336
  | 336 => 336
  | 360 => 4320
  | 504 => 362880
  | 612 => 4896
  | 660 => 1320
  | 1092 => 2184
  | 1224 => 4896
  | 1320 => 1320
  | 2184 => 2184
  | 2280 => 6840
  | 2448 => 4896
  | 3480 => 24360
  | _ => 0

theorem simpleAutMultiple_dvd_bound (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hm : Nat.card G ∈ simpleSocleOrders) : Nat.card (MulAut G) ∣ simpleAutMultiple (Nat.card G) := by
  simp only [simpleSocleOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h60 | h168 | h336 | h360 | h504 | h612 | h660 | h1092 | h1224 | h1320 | h2184 | h2280 | h2448 | h3480
  · rw [h60]
    exact card_mulAut_dvd_of_prime_successor_test (p := 5) (k := 12) (by decide) h60
      (by decide) (by decide) (by decide +kernel)
  · rw [h168]
    exact card_mulAut_dvd_of_prime_successor_test (p := 7) (k := 24) (by decide) h168
      (by decide) (by decide) (by decide +kernel)
  · rw [h336]
    exact card_mulAut_dvd_of_prime_successor_test (p := 7) (k := 48) (by decide) h336
      (by decide) (by decide) (by decide +kernel)
  · rw [h360]
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact card_mulAut_dvd_4320_of_ten_sylow_three (order_three_hundred_sixty_simple_card_sylow_three h360)
      (fun P => (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 40) h360 (by decide)).1)
      (fun hx hp hq => order_three_hundred_sixty_simple_sylow_three_ti h360
        (order_three_hundred_sixty_simple_index_ge_six h360) hx hp hq)
  · rw [h504]
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hc := order_five_hundred_four_simple_card_sylow_two h504
    have hρ := injective_sylow_action_of_simple (show 1 < Nat.card (Sylow 2 G) by rw [hc]; decide)
    have hd := Subgroup.card_dvd_of_injective (MulAction.toPermHom (MulAut G) (Sylow 2 G))
      (mulAut_sylow_action_injective hρ)
    rwa [Nat.card_perm, hc] at hd
  · rw [h612]
    exact card_mulAut_dvd_of_prime_successor_test (p := 17) (k := 36) (by decide) h612
      (by decide) (by decide) (by decide +kernel)
  · rw [h660]
    exact card_mulAut_dvd_of_prime_successor_test (p := 11) (k := 60) (by decide) h660
      (by decide) (by decide) (by decide +kernel)
  · rw [h1092]
    exact card_mulAut_dvd_of_prime_successor_test (p := 13) (k := 84) (by decide) h1092
      (by decide) (by decide) (by decide +kernel)
  · rw [h1224]
    exact card_mulAut_dvd_of_prime_successor_test (p := 17) (k := 72) (by decide) h1224
      (by decide) (by decide) (by decide +kernel)
  · rw [h1320]
    exact card_mulAut_dvd_of_prime_successor_test (p := 11) (k := 120) (by decide) h1320
      (by decide) (by decide) (by decide +kernel)
  · rw [h2184]
    exact card_mulAut_dvd_of_prime_successor_test (p := 13) (k := 168) (by decide) h2184
      (by decide) (by decide) (by decide +kernel)
  · rw [h2280]
    exact card_mulAut_dvd_of_prime_successor_test (p := 19) (k := 120) (by decide) h2280
      (by decide) (by decide) (by decide +kernel)
  · rw [h2448]
    exact card_mulAut_dvd_of_prime_successor_test (p := 17) (k := 144) (by decide) h2448
      (by decide) (by decide) (by decide +kernel)
  · rw [h3480]
    exact card_mulAut_dvd_of_prime_successor_test (p := 29) (k := 120) (by decide) h3480
      (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedThirteen
