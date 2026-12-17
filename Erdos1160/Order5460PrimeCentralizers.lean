module

public import Erdos1160.PrimeSylowNormalizerIncidence
public import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1980Simple
import Erdos1160.PrimeNormalizerInvolution
import Erdos1160.OrderFourHundredTwenty
import Erdos1160.SylowCore

/-! # The prime Sylow centralizers in a hypothetical simple group of order 5460 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order5460

local instance order5460PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order5460PrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance order5460PrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
local instance order5460PrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

private theorem sq_eq_one_of_fourth_eq_one (hG : Nat.card G = 5460) (x : G) (hx : x ^ 4 = 1) :
    x ^ 2 = 1 := by
  have hd : Nat.card (zpowers x) ∣ 2 ^ 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr hx
  obtain ⟨T, hT⟩ := (isPGroup_iff_card_dvd_pow.mpr (⟨2, hd⟩ : ∃ n, Nat.card (zpowers x) ∣ 2 ^ n)).exists_le_sylow
  obtain ⟨hc, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 1365) hG (by decide)
  have hn : ¬ IsCyclic T := fun h =>
    noncentral_sylow_normalizer_of_simple T (by rw [hc]; decide) (by rw [hi]; decide)
      (h.normalizer_le_centralizer (by rw [hG]; decide +kernel))
  rcases order_four_models T hc with h | h <;> obtain ⟨e⟩ := h
  · exact (hn ((MulEquiv.isCyclic e).mpr inferInstance)).elim
  let y : T := ⟨x, hT (mem_zpowers x)⟩
  have hy : y ^ 2 = 1 := by
    apply e.injective
    rw [map_pow, map_one, pow_two, IsKleinFour.mul_self]
  exact congrArg Subtype.val hy

private theorem two_dvd_centralizer {p : ℕ} [Fact p.Prime] (hG : Nat.card G = 5460)
    (P : Sylow p G) (hP : Nat.card P = p) (hN : 4 ∣ Nat.card (normalizer (P : Set G))) :
    2 ∣ Nat.card (centralizer (P : Set G)) := by
  obtain ⟨x, hx, hx2, hxc⟩ := exists_involution_centralizing_prime_subgroup_of_four_dvd_card_normalizer
    (Fact.out : p.Prime) P.toSubgroup hP hN (sq_eq_one_of_fourth_eq_one hG)
  let y : centralizer (P : Set G) := ⟨x, hxc⟩
  have hy : orderOf y = 2 := (Subgroup.orderOf_coe y).symm.trans (orderOf_eq_prime hx2 hx)
  exact hy ▸ orderOf_dvd_natCard y

private theorem centralizer_eq_of_test {p n c : ℕ} [Fact p.Prime]
    (hG : Nat.card G = 5460) (hns : ¬ Group.IsSolvable G) (P : Sylow p G)
    (hP : Nat.card P = p) (hN : Nat.card (normalizer (P : Set G)) = n) (hn : 0 < n)
    (test : ∀ a ∈ n.divisors, ∀ b ∈ (p - 1).divisors, a * b = n → 1 < b →
      (4 ∣ n → 2 ∣ a) → a = c) : Nat.card (centralizer (P : Set G)) = c := by
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hN] at hprod
  exact test _ (Nat.mem_divisors.mpr ⟨hprod ▸ dvd_mul_right _ _, hn.ne'⟩) _
    (Nat.mem_divisors.mpr ⟨hd, Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩)
    hprod hlt (fun hf => two_dvd_centralizer hG P hP (hN ▸ hf))

theorem five_centralizers (hG : Nat.card G = 5460) (hns : ¬ Group.IsSolvable G) :
    (Nat.card (Sylow 5 G) = 91 ∧ ∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G)) = 30) ∨
    (Nat.card (Sylow 5 G) = 546 ∧ ∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G)) = 5) := by
  let P₀ : Sylow 5 G := default
  have h (P : Sylow 5 G) := actual_incidence_conditions (a := 1092) 5 (by decide : 2 < 5460)
    hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (1092 : ℕ).divisors, primeSylowIncidenceConditions 5 5460 5 r →
      r = 91 ∨ r = 546 := by decide +kernel
  rcases test _ (h P₀).2.2.1 (h P₀).2.2.2 with hr | hr
  · left; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 60) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel
  · right; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 10) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel

theorem seven_centralizers (hG : Nat.card G = 5460) (hns : ¬ Group.IsSolvable G) :
    (Nat.card (Sylow 7 G) = 78 ∧ ∀ P : Sylow 7 G, Nat.card (centralizer (P : Set G)) = 35) ∨
    (Nat.card (Sylow 7 G) = 260 ∧ ∀ P : Sylow 7 G, Nat.card (centralizer (P : Set G)) = 7) := by
  let P₀ : Sylow 7 G := default
  have h (P : Sylow 7 G) := actual_incidence_conditions (a := 780) 5 (by decide : 2 < 5460)
    hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (780 : ℕ).divisors, primeSylowIncidenceConditions 5 5460 7 r →
      r = 78 ∨ r = 260 := by decide +kernel
  rcases test _ (h P₀).2.2.1 (h P₀).2.2.2 with hr | hr
  · left; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 70) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel
  · right; refine ⟨hr, fun P => ?_⟩
    apply centralizer_eq_of_test (n := 21) hG hns P (h P).1
      (by simpa only [hr] using (h P).2.1) (by decide)
    decide +kernel

theorem thirteen_centralizers (hG : Nat.card G = 5460) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 13 G) = 105 ∧ ∀ P : Sylow 13 G, Nat.card (centralizer (P : Set G)) = 26 := by
  let P₀ : Sylow 13 G := default
  have h (P : Sylow 13 G) := actual_incidence_conditions (a := 420) 5 (by decide : 2 < 5460)
    hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (420 : ℕ).divisors, primeSylowIncidenceConditions 5 5460 13 r → r = 105 := by decide +kernel
  have hr := test _ (h P₀).2.2.1 (h P₀).2.2.2
  refine ⟨hr, fun P => ?_⟩
  apply centralizer_eq_of_test (n := 52) hG hns P (h P).1
    (by simpa only [hr] using (h P).2.1) (by decide)
  decide +kernel

end Erdos1160.Order5460
