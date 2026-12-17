module

public import Erdos1160.Order20160Overgroups
public import Erdos1160.Order20160Pointed

import all Erdos1160.Order7200LineFlags

/-!
# A generating pair of orders three and seven

Fix a Sylow seven-subgroup. Each proper overgroup divisible by three
contains its normalizer and has Sylow three-subgroups of order three.
The order-three subgroups of all these overgroups therefore belong to
one conjugacy class. A second class supplies a generator.
-/

@[expose] public section

open Subgroup MulAction Erdos1160.SeedThirteen.Order7200

namespace Erdos1160.Order20160

attribute [local instance] subgroupConj

local instance pairThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance pairSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

set_option maxHeartbeats 3200000

private theorem conjugate_in_overgroup {G : Type} [Group G] [Finite G]
    (H S L : Subgroup G) (hh : Nat.card H = 21 ∨ Nat.card H = 168)
    (hs : Nat.card S = 3) (hl : Nat.card L = 3) (hS : S ≤ H) (hL : L ≤ H) :
    L ∈ orbit G S := by
  have hpow : 3 = 3 ^ (Nat.card H).factorization 3 := by
    rcases hh with hh | hh <;> rw [hh] <;> decide +kernel
  let P : Sylow 3 H := Sylow.ofCard (S.subgroupOf H)
    ((Nat.card_congr (subgroupOfEquivOfLe hS).toEquiv).trans (hs.trans hpow))
  let Q : Sylow 3 H := Sylow.ofCard (L.subgroupOf H)
    ((Nat.card_congr (subgroupOfEquivOfLe hL).toEquiv).trans (hl.trans hpow))
  obtain ⟨g, hg⟩ := exists_smul_eq H P Q
  refine ⟨g.val, ?_⟩
  have he := congrArg (fun R : Sylow 3 H => R.toSubgroup.map H.subtype) hg
  change ((S.subgroupOf H).map (MulAut.conj g).toMonoidHom).map H.subtype =
    (L.subgroupOf H).map H.subtype at he
  rw [map_subgroupOf_eq_of_le hL, map_map] at he
  change S.map (MulAut.conj g.val).toMonoidHom = L
  have hm := congrArg (Subgroup.map (MulAut.conj g.val).toMonoidHom)
    (map_subgroupOf_eq_of_le hS)
  rw [map_map] at hm
  exact hm.symm.trans he

theorem pair_action (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360)
    (hr : Nat.card (Sylow 5 G) = 336) : PairAction G := by
  obtain ⟨ha, L, z, hl, hz, hne⟩ := index_and_lines G hG h hr
  refine ⟨ha, ?_⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [hG]; decide)
  let Y : Sylow 7 G := Sylow.ofCard (zpowers b) (by rw [Nat.card_zpowers, hb, hG]; decide +kernel)
  let N := normalizer (Y : Set G)
  have hn : Nat.card N = 21 := by
    have he := N.card_mul_index
    rw [← Y.card_eq_index_normalizer, seven_count G hG h, hG] at he
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hn]; decide)
  let S := zpowers (u : G)
  have hs : Nat.card S = 3 := (Nat.card_zpowers _).trans ((orderOf_coe u).trans hu)
  have ho (R : Subgroup G) (hR : Nat.card R = 3) (hp : R ⊔ zpowers b ≠ ⊤) :
      R ∈ orbit G S := by
    let H := R ⊔ zpowers b
    have hrh : R ≤ H := le_sup_left
    obtain ⟨hh, hnh⟩ := seven_overgroup G hG h Y H hp (hR ▸ card_dvd_of_le hrh) le_sup_right
    exact conjugate_in_overgroup H S R hh hs hR ((zpowers_le.mpr u.property).trans hnh) hrh
  by_cases hgen : L ⊔ zpowers b = ⊤
  · obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := L) 3 (by rw [hl])
    have hao : orderOf (a : G) = 3 := (orderOf_coe a).trans ha
    have hL : zpowers (a : G) = L :=
      eq_of_le_of_card_ge (zpowers_le.mpr a.property) (by rw [Nat.card_zpowers, hao, hl])
    exact ⟨a, b, hao, hb, by rw [hL, hgen]⟩
  refine ⟨z, b, hz, hb, ?_⟩
  by_contra hp
  obtain ⟨g, hg⟩ := ho L hl hgen
  obtain ⟨t, ht⟩ := ho (zpowers z) ((Nat.card_zpowers _).trans hz) hp
  apply hne
  change g • S = L at hg
  refine ⟨t * g⁻¹, ?_⟩
  change (t * g⁻¹) • L = zpowers z
  rw [← hg, mul_smul, inv_smul_smul]
  exact ht

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.pair_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.pair_action
