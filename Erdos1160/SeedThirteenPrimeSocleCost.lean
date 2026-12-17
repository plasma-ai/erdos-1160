module

public import Erdos1160.SingleSimpleSocleTerminal
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.Order1680NonsolvableCount
import Erdos1160.Order2184NonsolvableCount
import Erdos1160.Order2448NonsolvableCount
import all Erdos1160.CumulativeTwelveTwiceSixtyPrime
import all Erdos1160.Order1092Count
import all Erdos1160.Order1320Count
import all Erdos1160.Order660Count
import all Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import all Erdos1160.OrderOneHundredSixtyEight
import all Erdos1160.OrderOneThousandTwoHundredTwentyFourSharp
import all Erdos1160.OrderSixHundredTwelve
import all Erdos1160.OrderThreeHundredSixtySharp
import all Erdos1160.OrderThreeHundredThirtySix

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def primeSocleTerminals : Finset ℕ := [60, 120, 168, 336, 360, 504, 612, 660, 1092, 1224, 1320, 2184, 2280, 2448, 3480].toFinset

def primeSocleTerminalCap : ℕ → ℕ
  | 60 => 1
  | 120 => 1
  | 168 => 1400
  | 336 => 93864
  | 360 => 285194
  | 504 => 873880
  | 612 => 10322248
  | 660 => 660
  | 1092 => 372
  | 1224 => 83266512
  | 1320 => 522330816
  | 2184 => 39953376
  | 2280 => 4608
  | 2448 => 5329056896
  | 3480 => 1536
  | _ => 0

private theorem nonsolvable_of_radical_free {G : FiniteGrp.{0}} (hG : 1 < Nat.card G)
    (hr : solvableRadical G = ⊥) : ¬ Group.IsSolvable G := by
  intro h
  let : Group.IsSolvable G := h
  have hle := le_solvableRadical (⊤ : Subgroup G)
  have he : (⊤ : Subgroup G) = ⊥ := le_bot_iff.mp (hr ▸ hle)
  exact (not_le_of_gt hG) (by rw [← Subgroup.card_top (G := G), he, Subgroup.card_bot])

private theorem terminal_le {d : ℕ} (hd : d ∈ primeSocleTerminals) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ primeSocleTerminalCap d := by
  have h : gWith (fun E => solvableRadical E = ⊥) d ≤ g d :=
    Set.ncard_le_ncard (Set.image_mono fun _ hE => hE.1) (classes_finite d)
  have hs (hd : 1 < d) : gWith (fun E => solvableRadical E = ⊥) d ≤
      gWith (fun G => ¬ Group.IsSolvable G) d :=
    Higman.gWith_le_of_order_cover fun G hG hR => nonsolvable_of_radical_free (hG ▸ hd) hR
  simp only [primeSocleTerminals, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gWith_order_sixty_radical_free_le_one
  · exact gWith_order_one_hundred_twenty_radical_free_le_one
  · exact h.trans g_one_hundred_sixty_eight_le_1400
  · exact h.trans g_three_hundred_thirty_six_le_93864
  · exact h.trans g_three_hundred_sixty_le_285194
  · exact h.trans g_five_hundred_four_le_873880
  · exact h.trans g_six_hundred_twelve_le
  · exact h.trans order660_le
  · exact h.trans order1092_le
  · exact h.trans g_one_thousand_two_hundred_twenty_four_sharp_le
  · exact h.trans order1320_le
  · exact (hs (by decide)).trans gWith_order2184_nonsolvable_le
  · exact h.trans g_order2280_le
  · exact (hs (by decide)).trans gWith_order2448_nonsolvable_le
  · exact h.trans g_order3480_le

abbrev primeSocleTerminalCertificate (n : ℕ) (D : Finset ℕ) :=
  (∀ a ∈ simpleSocleOrders, ∀ b ∈ simpleSocleOrders, ¬ a * b ∣ n) ∧
  (∀ s ∈ simpleSocleOrders, s ∣ n → ∀ d ∈ socleFactoredDivisors (n.gcd (simpleAutMultiple s)), s ∣ d → d ∈ D) ∧
  D ⊆ primeSocleTerminals

theorem cost_of_primeSocleCertificates {n : ℕ} (hn : 0 < n) (D : Finset ℕ)
    (hdiv : primeSocleDivisorCertificate n) (hterm : primeSocleTerminalCertificate n D)
    (fuel : ℕ) (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤
      ∑ d ∈ D, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d fuel n := by
  apply nonsolvable_le_sum_of_radical_quotient_cost hn D primeSocleTerminalCap ?_
    (fun d hd => terminal_le (hterm.2.2 hd)) hu
  intro G hG hns
  obtain ⟨s, hs, hd, ha⟩ := exists_single_simple_radical_quotient_bounds
    (fun H hi h => @simple_card_mem_of_primeSocleDivisorCertificate n hn.ne' hdiv H hi h)
    (fun H hi => @simpleAutMultiple_dvd_bound H hi) hterm.1 G hG hns
  have hc : Nat.card (G ⧸ solvableRadical G) ∣ n := hG ▸ (solvableRadical G).card_quotient_dvd_card
  refine hterm.2.1 s hs (hd.trans hc) _ ?_ hd
  rw [socleFactoredDivisors_eq]
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hc ha, (Nat.gcd_pos_of_pos_left _ hn).ne'⟩

end Erdos1160.SeedThirteen
