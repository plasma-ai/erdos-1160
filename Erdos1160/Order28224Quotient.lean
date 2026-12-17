module

public import Erdos1160.Order28224Seven
public import Erdos1160.SmallDegreeExclusions
import all Erdos1160.Order4032SevenNormalizerMaximal

/-!
# The quotient of a shared line normalizer at order 28224

The normalizer modulo the shared subgroup has order 112. Its eight
Sylow seven-subgroups would be self-centralizing, since the element
inverting a Sylow subgroup also acts by inversion on its image.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160.Order28224

local instance quotientSevenPrime : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem quotient_obstruction {J : Type} [Group J] [Finite J]
    (hJ : Nat.card J = 112) (V : Sylow 7 J) (hs : Nat.card (Sylow 7 J) = 8)
    (u : J) (hu : u ∈ normalizer (V : Set J))
    (hi : ∀ x ∈ V, u * x * u⁻¹ = x⁻¹) : False := by
  have hV : Nat.card V = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul V (a := 1) (k := 16) hJ (by decide)).1
  have hN : Nat.card (normalizer (V : Set J)) = 14 := by
    have h := (normalizer (V : Set J)).card_mul_index
    rw [← V.card_eq_index_normalizer, hs, hJ] at h
    omega
  have hn : u ∉ centralizer (V : Set J) := by
    intro h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := V) 7 (by rw [hV])
    have he := hi x x.property
    rw [← mem_centralizer_iff.mp h x x.property, mul_inv_cancel_right] at he
    have hpow : x ^ 2 = 1 := by
      apply Subtype.ext
      rw [pow_two, Subgroup.coe_mul, Subgroup.coe_one]
      exact mul_eq_one_iff_eq_inv.mpr he
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [hx] at hd
    exact (by decide : ¬ 7 ∣ 2) hd
  let : IsCyclic V := isCyclic_of_prime_card hV
  apply order112_no_self_centralizing_seven hJ V _ hs
  have hlt : centralizer (V : Set J) < normalizer (V : Set J) :=
    lt_of_le_of_ne (centralizer_le_normalizer _) fun h => hn (h.symm ▸ hu)
  have hc := card_lt_of_lt hlt
  have hv := card_dvd_of_le V.le_centralizer
  change Nat.card (centralizer (V.toSubgroup : Set J)) < _ at hc
  rw [hN] at hc
  rw [hV] at hv
  exact (eq_of_le_of_card_ge V.le_centralizer (by rw [hV]; omega)).ge

set_option maxHeartbeats 1600000 in
theorem simple_28224_eq_zero : gWith (fun G => IsSimpleGroup G) 28224 = 0 := by
  apply SeedFifteen.simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  obtain ⟨R, P, t, hR, hH, _, hRP, hm, hM, ht, hinv⟩ := shared_normalizer hG hns
  let H := normalizer (R : Set G)
  let D := R.subgroupOf H
  let : D.Normal := (normal_subgroupOf_iff_le_normalizer le_normalizer).mpr le_rfl
  have hD : Nat.card D = 7 :=
    (Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv).trans hR
  let J := H ⧸ D
  have hJ : Nat.card J = 112 := by
    have h := D.card_mul_index
    rw [hD, D.index_eq_card, hH] at h
    change 7 * Nat.card J = 784 at h
    omega
  have hp : P.toSubgroup ≤ H := P.le_normalizer.trans hm
  let A := P.subtype hp
  have hn : Nat.card (normalizer (A : Set H)) = 98 := by
    rw [show normalizer (A : Set H) = (normalizer (P : Set G)).subgroupOf H from
      (subgroupOf_normalizer_eq hp).symm]
    exact (Nat.card_congr (subgroupOfEquivOfLe hm).toEquiv).trans hM
  have hindex : (normalizer (A : Set H)).index = 8 := by
    have h := (normalizer (A : Set H)).card_mul_index
    rw [hn, hH] at h
    omega
  let q := QuotientGroup.mk' D
  let hq := QuotientGroup.mk'_surjective D
  let V := A.mapSurjective hq
  have hpre : V.toSubgroup.comap q = A.toSubgroup := by
    change (A.toSubgroup.map q).comap q = A.toSubgroup
    apply comap_map_eq_self
    rw [show q.ker = D from QuotientGroup.ker_mk' D]
    exact fun _ hx => hRP hx
  have hnorm : (normalizer (V : Set J)).comap q = normalizer (A : Set H) := by
    change (normalizer (V.toSubgroup : Set J)).comap q = normalizer (A : Set H)
    rw [comap_normalizer_eq_of_surjective V.toSubgroup (show Function.Surjective q from hq),
      hpre]
    rfl
  have hs : Nat.card (Sylow 7 J) = 8 := by
    rw [V.card_eq_index_normalizer, ← (normalizer (V : Set J)).index_comap_of_surjective hq,
      hnorm, hindex]
  let u : H := ⟨t, hm ht⟩
  apply quotient_obstruction hJ V hs (q u)
  · change u ∈ (normalizer (V : Set J)).comap q
    rw [hnorm, show normalizer (A : Set H) = (normalizer (P : Set G)).subgroupOf H from
      (subgroupOf_normalizer_eq hp).symm]
    exact ht
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
    apply congrArg q
    apply Subtype.ext
    exact hinv x hx

end Erdos1160.Order28224

/-- info: 'Erdos1160.Order28224.simple_28224_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order28224.simple_28224_eq_zero
