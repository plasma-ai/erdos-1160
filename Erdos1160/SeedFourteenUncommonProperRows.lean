module

public import Erdos1160.SeedThirteenFullSimpleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import Erdos1160.Order2464And3432Solvable
import Erdos1160.Order2808Solvable
import Erdos1160.Order3648Solvable
import Erdos1160.Order3744Solvable
import Erdos1160.Order5148Solvable
import Erdos1160.Order5472Solvable
import Erdos1160.Order6864Simple
import Erdos1160.Order7488Solvable

public section

open Finset Subgroup
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def uncommonProperOrders : Finset ℕ := {1404, 1716, 3432, 3648, 3744, 5148, 5472, 6864, 7488}

private theorem uncommonProperOrders_false (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hn : ¬ Group.IsSolvable G) (hg : Nat.card G ∈ uncommonProperOrders) : False := by
  simp only [uncommonProperOrders, mem_insert, mem_singleton] at hg
  rcases hg with h | h | h | h | h | h | h | h | h
  · exact hn (isSolvable_of_card_dvd_order2808 G (h ▸ (by decide : 1404 ∣ 2808)))
  · exact hn (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder (n := 3432) (by decide) G
      (h ▸ (by decide : 1716 ∣ 3432)))
  · exact hn (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder (n := 3432) (by decide) G (h ▸ dvd_rfl))
  · exact hn (isSolvable_of_order3648 G h)
  · exact hn (isSolvable_of_order3744 G h)
  · exact hn (isSolvable_of_order5148 G h)
  · exact hn (isSolvable_of_order5472 G h)
  · exact false_of_simple_order6864 G h
  · exact hn (isSolvable_of_order7488 G h)

private theorem nonsolvable_le_simple_of_uncommon_proper {n : ℕ} (hgt : 1 < n)
    (hcert : ∀ m ∈ socleFactoredDivisors n, m ≠ n → m ∈ uncommonProperOrders ∨ excludedSocleOrder m) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n := by
  apply Higman.gWith_le_of_order_cover
  intro G hG hn
  have hproper (K : FiniteGrp.{0}) (hd : Nat.card K ∣ n) (hl : Nat.card K < n) : Group.IsSolvable K := by
    apply isSolvable_of_simple_divisor_orders (n := Nat.card K) _ K rfl
    intro H hh hi
    let : IsSimpleGroup H := hi
    by_contra hns
    have hm : Nat.card H ∈ socleFactoredDivisors n :=
      socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hh.trans hd, by omega⟩
    exact (hcert _ hm ((Nat.le_of_dvd Nat.card_pos hh).trans_lt hl).ne).elim
      (uncommonProperOrders_false H hns) (excludedSocleOrder_false H hns)
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hG ▸ hgt)
  refine ⟨fun N hnormal => ?_⟩
  by_contra! he
  let : N.Normal := hnormal
  have hlt : Nat.card N < Nat.card G := by
    rw [← N.card_mul_index]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (one_lt_index_of_ne_top he.2)
  have hq : Nat.card (G ⧸ N) < Nat.card G := by
    rw [card_eq_card_quotient_mul_card_subgroup N]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr he.1)
  have hdq : Nat.card (G ⧸ N) ∣ Nat.card G := ⟨Nat.card N, card_eq_card_quotient_mul_card_subgroup N⟩
  let : Group.IsSolvable N := hproper (FiniteGrp.of N)
    (hG ▸ N.card_subgroup_dvd_card) (hG ▸ hlt)
  let : Group.IsSolvable (G ⧸ N) := hproper (FiniteGrp.of (G ⧸ N))
    (hG ▸ hdq) (hG ▸ hq)
  exact hn (Group.isSolvable_of_subgroup_quotient N)

theorem nonsolvable_le_simple_10296 :
    gWith (fun G => ¬ Group.IsSolvable G) 10296 ≤ gWith (fun G => IsSimpleGroup G) 10296 :=
  nonsolvable_le_simple_of_uncommon_proper (by decide) (by decide +kernel)

theorem nonsolvable_le_simple_10944 :
    gWith (fun G => ¬ Group.IsSolvable G) 10944 ≤ gWith (fun G => IsSimpleGroup G) 10944 :=
  nonsolvable_le_simple_of_uncommon_proper (by decide) (by decide +kernel)

theorem nonsolvable_le_simple_13728 :
    gWith (fun G => ¬ Group.IsSolvable G) 13728 ≤ gWith (fun G => IsSimpleGroup G) 13728 :=
  nonsolvable_le_simple_of_uncommon_proper (by decide) (by decide +kernel)

theorem nonsolvable_le_simple_14976 :
    gWith (fun G => ¬ Group.IsSolvable G) 14976 ≤ gWith (fun G => IsSimpleGroup G) 14976 :=
  nonsolvable_le_simple_of_uncommon_proper (by decide) (by decide +kernel)

theorem nonsolvable_le_simple_15444 :
    gWith (fun G => ¬ Group.IsSolvable G) 15444 ≤ gWith (fun G => IsSimpleGroup G) 15444 :=
  nonsolvable_le_simple_of_uncommon_proper (by decide) (by decide +kernel)

end Erdos1160.SeedFourteen
