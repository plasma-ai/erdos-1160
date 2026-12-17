module

public import Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Finset Subgroup

namespace Erdos1160.SeedThirteen

/-- If every proper simple divisor is solvable, any nonsolvable group of order n is simple. -/
theorem isSimpleGroup_of_excluded_proper_simple_divisors {n : ℕ} (hgt : 1 < n)
    (hcert : ∀ m ∈ socleFactoredDivisors n, m ≠ n → ¬ sylowNecessary m)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hn : ¬ Group.IsSolvable G) : IsSimpleGroup G := by
  have hproper (K : FiniteGrp.{0}) (hd : Nat.card K ∣ n) (hl : Nat.card K < n) : Group.IsSolvable K := by
    apply isSolvable_of_simple_divisor_orders (n := Nat.card K) _ K rfl
    intro H hh hi
    let : IsSimpleGroup H := hi
    by_contra hns
    have hm : Nat.card H ∈ socleFactoredDivisors n := by
      rw [socleFactoredDivisors_eq]
      exact Nat.mem_divisors.mpr ⟨hh.trans hd, by omega⟩
    exact hcert _ hm ((Nat.le_of_dvd Nat.card_pos hh).trans_lt hl).ne (sylowNecessary_of_simple H hns)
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem isSimpleGroup_of_order4960_nonsolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 4960)
    (hn : ¬ Group.IsSolvable G) : IsSimpleGroup G := by
  apply isSimpleGroup_of_excluded_proper_simple_divisors (by decide : 1 < 4960) _ G hG hn
  have hc : ∀ m ∈ socleFactoredDivisors 4960, m ≠ 4960 → impossibleProper m := by decide +kernel
  exact fun m hm he => impossibleProper_sound (hc m hm he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem isSimpleGroup_of_order6072_nonsolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 6072)
    (hn : ¬ Group.IsSolvable G) : IsSimpleGroup G := by
  apply isSimpleGroup_of_excluded_proper_simple_divisors (by decide : 1 < 6072) _ G hG hn
  have hc : ∀ m ∈ socleFactoredDivisors 6072, m ≠ 6072 → impossibleProper m := by decide +kernel
  exact fun m hm he => impossibleProper_sound (hc m hm he)

end Erdos1160.SeedThirteen
