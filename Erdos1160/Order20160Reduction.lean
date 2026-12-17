module

public import Erdos1160.Order20160SmallCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFourHundredTwenty
import Erdos1160.SeedThirteenPrimeSocleDivisors

/-!
# A subgroup criterion for the remaining simple group count

A proper subgroup of order greater than 360 has index at most 45
or order 420. In the latter case its normal subgroup of order seven
gives a coset action of smaller degree.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem small_action {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (H : Subgroup G) (hH : H ≠ ⊤) (hbig : 360 < Nat.card H) : SmallAction G := by
  have ht : ∀ d ∈ SeedThirteen.socleFactoredDivisors 20160, 360 < d →
      20160 / d ≤ 45 ∨ d = 420 := by decide +kernel
  have hd := ht _ (SeedThirteen.socleFactoredDivisors_eq _ ▸
    Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩) hbig
  rcases hd with hi | h
  · rw [← hG, ← H.index_eq_card_div] at hi
    exact exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index H hH rfl)
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨U, hn, hu⟩ := exists_normal_seven_of_card_four_hundred_twenty h
  let R := U.map H.subtype
  have hr : Nat.card R = 7 := (card_map_of_injective H.subtype_injective).trans hu
  let P : Sylow 7 G := Sylow.ofCard R (by rw [hr, hG]; decide +kernel)
  have hle : R ≤ H := by
    rw [show H = H.subtype.range from H.range_subtype.symm]
    exact map_le_range _ _
  have hn' : (R.subgroupOf H).Normal := by
    change ((U.map H.subtype).comap H.subtype).Normal
    rwa [comap_map_eq_self_of_injective H.subtype_injective]
  let N := normalizer (P : Set G)
  have hhn : H ≤ N := (normal_subgroupOf_iff_le_normalizer hle).mp hn'
  have hproper : N ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h' | h'
    · rw [h', card_bot] at hr
      contradiction
    · rw [h', card_top, hG] at hr
      contradiction
  have hi : N.index ≤ 48 := (index_antitone hhn).trans (by rw [index_eq_card_div, hG, h])
  have hm := card_sylow_modEq_one 7 G
  rw [P.card_eq_index_normalizer] at hm
  change N.index % 7 = 1 at hm
  exact exists_embedding_perm_of_le (show N.index ≤ 45 by omega)
    (exists_embedding_of_simple_subgroup_index N hproper rfl)

/-- Simple groups with a proper subgroup of order greater than 360
account for at most `2^150` isomorphism classes at order 20160. -/
theorem large_subgroup_count :
    gWith (fun G => IsSimpleGroup G ∧ ∃ H : Subgroup G, H ≠ ⊤ ∧ 360 < Nat.card H) 20160 ≤
      2 ^ 150 := by
  refine (Higman.gWith_le_of_order_cover ?_).trans small_action_count
  rintro G hG ⟨hs, H, hp, hb⟩
  let : IsSimpleGroup G := hs
  exact ⟨hs, small_action hG H hp hb⟩

/-- It suffices to find one proper subgroup of order greater than 360
in each simple group of order 20160. -/
theorem simple_count_of_subgroup
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = 20160 → IsSimpleGroup G →
      ∃ H : Subgroup G, H ≠ ⊤ ∧ 360 < Nat.card H) :
    gWith (fun G => IsSimpleGroup G) 20160 ≤ 2 ^ 150 :=
  (Higman.gWith_le_of_order_cover (fun G hG hs => ⟨hs, h G hG hs⟩)).trans large_subgroup_count

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.large_subgroup_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.large_subgroup_count

/-- info: 'Erdos1160.Order20160.simple_count_of_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.simple_count_of_subgroup
