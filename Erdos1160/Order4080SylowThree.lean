module

public import Erdos1160.Order4080SimpleReduction
import all Erdos1160.Order4080SimpleReduction
import Erdos1160.SolvableOrderOneTwenty
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order1680SimpleNormalizers

/-!
# The odd centralizers at simple order 4080
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Each Sylow three subgroup has a cyclic centralizer of order fifteen. -/
theorem order4080_simple_sylow_three {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4080) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 3 G) = 136 ∧ (∀ T : Sylow 3 G, Nat.card (centralizer (T : Set G)) = 15) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨_, h5, _, hc5⟩ := order4080_simple_sylow_five_seventeen hG hns
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 816) hG (by decide)).1
  let C := centralizer (P : Set G)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := C) 3 ((hc5 P).symm ▸ (by decide : 3 ∣ 15))
  let L := zpowers (y : G)
  have hL := (Nat.card_zpowers (y : G)).trans ((Subgroup.orderOf_coe y).trans hy)
  let T : Sylow 3 G := Sylow.ofCard L (by rw [hL, hG]; decide +kernel)
  have hTN : (P : Subgroup G) ≤ normalizer (T : Set G) :=
    (Subgroup.le_centralizer_iff.mp (show L ≤ C from zpowers_le.mpr y.property)).trans
      (Subgroup.centralizer_le_normalizer _)
  let N := normalizer (T : Set G)
  have hd5 : 5 ∣ Nat.card N := (dvd_of_eq hP.symm).trans (Subgroup.card_dvd_of_le hTN)
  have hboth : 5 * Nat.card (Sylow 3 G) ∣ 5 * 816 := by
    have hh := Nat.mul_dvd_mul hd5 (dvd_refl (Nat.card (Sylow 3 G)))
    rw [T.card_eq_index_normalizer, Subgroup.card_mul_index, hG] at hh
    simpa only [T.card_eq_index_normalizer] using hh
  have hT (U : Sylow 3 G) : Nat.card U = 3 ∧ U.index = 1360 :=
    sylow_card_index_of_card_eq_prime_pow_mul U (a := 1) (k := 1360) hG (by decide)
  have hd : Nat.card (Sylow 3 G) ∣ 272 :=
    calc
      _ ∣ Nat.gcd 1360 816 := Nat.dvd_gcd
        ((hT T).2 ▸ T.card_dvd_index) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hboth)
      _ = 272 := by decide +kernel
  have test : ∀ n ∈ (272 : ℕ).divisors, 17 ≤ n → n ≡ 1 [MOD 3] → n = 34 ∨ n = 136 := by decide +kernel
  have hcount : Nat.card (Sylow 3 G) = 136 := by
    refine (test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
      (simple_sylow_index_ge_seventeen hG T (by rw [(hT T).1]; decide))
      (card_sylow_modEq_one 3 G)).resolve_left ?_
    intro h34
    have hN : Nat.card N = 120 := by
      have h := N.card_mul_index
      rw [← T.card_eq_index_normalizer, h34, hG] at h
      omega
    let R := T.toSubgroup.subgroupOf N
    have hR : Nat.card R = 3 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show T.toSubgroup ≤ N from Subgroup.le_normalizer)).toEquiv).trans (hT T).1
    let : R.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer Subgroup.le_normalizer).mpr le_rfl
    have hQ : Nat.card (N ⧸ R) = 40 := by rw [← R.index_eq_card, R.index_eq_card_div, hR, hN]
    let : Group.IsSolvable R := isSolvable_of_primeFactors_card_le_two (FiniteGrp.of R)
      (by change (Nat.card R).primeFactors.card ≤ 2; rw [hR]; decide +kernel)
    let : Group.IsSolvable (N ⧸ R) := isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (N ⧸ R))
      (by change (Nat.card (N ⧸ R)).primeFactors.card ≤ 2; rw [hQ]; decide +kernel)
    let : Group.IsSolvable N := Group.isSolvable_of_subgroup_quotient R
    obtain ⟨U, hn, hu⟩ := exists_normal_five_of_solvable_card_one_twenty hN
    let E := U.map N.subtype
    have hE : Nat.card E = 5 := (Subgroup.card_map_of_injective N.subtype_injective).trans hu
    let V : Sylow 5 G := Sylow.ofCard E (by rw [hE, hG]; decide +kernel)
    have hNV : N ≤ normalizer (V : Set G) := by
      apply (Subgroup.normal_subgroupOf_iff_le_normalizer (show E ≤ N from Subgroup.map_subtype_le U)).mp
      change ((U.map N.subtype).comap N.subtype).Normal
      rwa [Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
    have hle := Subgroup.card_le_of_le hNV
    have hh := (normalizer (V : Set G)).card_mul_index
    rw [← V.card_eq_index_normalizer, h5, hG] at hh
    rw [hN] at hle
    omega
  refine ⟨hcount, fun U => ?_⟩
  have hn := (normalizer (U : Set G)).card_mul_index
  rw [← U.card_eq_index_normalizer, hcount, hG] at hn
  obtain ⟨he, hd, hp⟩ := order1680_prime_sylow_centralizer_arithmetic hns U (hT U).1
  have hr : Nat.card U.toSubgroup.normalizerMonoidHom.range = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (by omega)
  rw [hr] at he
  omega

end Erdos1160
