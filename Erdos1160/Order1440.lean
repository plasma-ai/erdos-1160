module

public import Erdos1160.Order1440NonsolvableCount

import all Erdos1160.Order720SharedThreeNormalizer
import all Erdos1160.Order720SimpleChart
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order1440ProperNormal
import Erdos1160.Order1440SharedThreeFixedPoints
import Erdos1160.Order1440SharedThreeGraph
import Erdos1160.Order1440SimpleChart
import Erdos1160.OrderThreeHundredSixtySimpleSylow
import Erdos1160.OrderThreeHundredSixtySimpleSylowThree
import Erdos1160.TISylowOrbit

/-!
# The nonsolvable count at order 1440

Every radical-free group has a faithful degree-ten action with a marked
point stabilizer. The smaller radical quotients use the chief-factor count.
-/

@[expose] public section

namespace Erdos1160

private theorem simple_order720_card_sylow_three {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 720) : Nat.card (Sylow 3 G) = 10 := by
  let P : Sylow 3 G := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 80) hG (by decide)
  have hmin : 7 ≤ Nat.card (Sylow 3 G) := P.card_eq_index_normalizer ▸
    simple_order720_index_ge_seven hG _ (simple_order720_proper_normalizer hG
      (by rw [hP]; decide) (by rw [hP]; decide))
  have hd : Nat.card (Sylow 3 G) ∣ 80 := hPi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one_of_trivial_intersections P
    (fun hx hP' hR' => simple_order720_sylow_three_ti hG hx hP' hR')
  rw [hP] at hm
  have htest : ∀ i : Fin 81, 7 ≤ i.val → i.val ∣ 80 → i.val ≡ 1 [MOD 9] → i.val = 10 := by
    decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hmin hd hm

private theorem order1440_radical_free_degree_ten_chart (G : FiniteGrp.{0})
    (hG : Nat.card G = 1440) (hR : solvableRadical G = ⊥) : HasOrder1440DegreeTenChart G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hrad (N : Subgroup G) (hN : N.Normal) (hSN : Group.IsSolvable N) : N = ⊥ := by
    let : N.Normal := hN
    let : Group.IsSolvable N := hSN
    exact le_bot_iff.mp (hR ▸ le_solvableRadical N)
  by_cases hs : IsSimpleGroup G
  · let : IsSimpleGroup G := hs
    exact simple_order1440_degree_ten_chart_of_no_shared_three G hG
      (order1440_radical_free_card_normalizer_five hG hrad)
      (simple_order1440_no_shared_three_normalizer_seventy_two hG)
      (simple_order1440_no_shared_three_normalizer_one_hundred_forty_four hG)
  · let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
    have hex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! hc
      exact hs ⟨fun N hN => or_iff_not_imp_left.mpr (hc N hN)⟩
    obtain ⟨N, hN, hb, ht⟩ := hex
    let : N.Normal := hN
    obtain ⟨S, hSn, hSs, hS⟩ := order1440_exists_normal_simple_of_proper_normal hG hrad N hb ht
    let : S.Normal := hSn
    let : IsSimpleGroup S := hSs
    rcases hS with h360 | h720
    · exact order1440_degree_ten_chart_of_normal_simple G hG hrad S (Or.inl h360)
        (order_three_hundred_sixty_simple_card_sylow_three h360)
        (order_three_hundred_sixty_simple_sylow_three_ti h360
          (order_three_hundred_sixty_simple_index_ge_six h360))
    · exact order1440_degree_ten_chart_of_normal_simple G hG hrad S (Or.inr h720)
        (simple_order720_card_sylow_three h720) (simple_order720_sylow_three_ti h720)

/-- There are at most 1297294411136 nonsolvable isomorphism classes at order 1440. -/
theorem gWith_nonsolvable_order1440_le :
    gWith (fun G => ¬ Group.IsSolvable G) 1440 ≤ 1297294411136 :=
  gWith_nonsolvable_order1440_le_of_radical_free_bound
    ((Higman.gWith_le_of_order_cover order1440_radical_free_degree_ten_chart).trans
      gWith_order1440_degree_ten_chart_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsolvable_order1440_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_order1440_le
