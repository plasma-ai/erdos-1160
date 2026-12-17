module

public import Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order2464And3432Solvable
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040InvolutionBudget
import Erdos1160.SylowFourInvolutionFusion
public import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1980Simple
import Erdos1160.PrimeNormalizerInvolution
import Erdos1160.OrderFourHundredTwenty
import Erdos1160.SylowCore

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order16380

local instance order16380PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order16380PrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance order16380PrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
local instance order16380PrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem sq_eq_one_of_fourth_eq_one (hG : Nat.card G = 16380) (x : G) (hx : x ^ 4 = 1) :
    x ^ 2 = 1 := by
  have hd : Nat.card (zpowers x) ∣ 2 ^ 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_iff_pow_eq_one.mpr hx
  obtain ⟨T, hT⟩ := (isPGroup_iff_card_dvd_pow.mpr (⟨2, hd⟩ : ∃ n, Nat.card (zpowers x) ∣ 2 ^ n)).exists_le_sylow
  obtain ⟨hc, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 4095) hG (by decide)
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

theorem two_dvd_centralizer {p : ℕ} [Fact p.Prime] (hG : Nat.card G = 16380)
    (P : Sylow p G) (hP : Nat.card P = p) (hN : 4 ∣ Nat.card (normalizer (P : Set G))) :
    2 ∣ Nat.card (centralizer (P : Set G)) := by
  obtain ⟨x, hx, hx2, hxc⟩ := exists_involution_centralizing_prime_subgroup_of_four_dvd_card_normalizer
    (Fact.out : p.Prime) P.toSubgroup hP hN (sq_eq_one_of_fourth_eq_one hG)
  let y : centralizer (P : Set G) := ⟨x, hxc⟩
  have hy : orderOf y = 2 := (Subgroup.orderOf_coe y).symm.trans (orderOf_eq_prime hx2 hx)
  exact hy ▸ orderOf_dvd_natCard y

theorem centralizer_eq_of_test {p n c : ℕ} [Fact p.Prime]
    (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) (P : Sylow p G)
    (hP : Nat.card P = p) (hN : Nat.card (normalizer (P : Set G)) = n) (hn : 0 < n)
    (test : ∀ a ∈ n.divisors, ∀ b ∈ (p - 1).divisors, a * b = n → 1 < b →
      (4 ∣ n → 2 ∣ a) → a = c) : Nat.card (centralizer (P : Set G)) = c := by
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hN] at hprod
  exact test _ (Nat.mem_divisors.mpr ⟨hprod ▸ dvd_mul_right _ _, hn.ne'⟩) _
    (Nat.mem_divisors.mpr ⟨hd, Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩)
    hprod hlt (fun hf => two_dvd_centralizer hG P hP (hN ▸ hf))

theorem thirteen (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) (P : Sylow 13 G) :
    Nat.card P = 13 ∧ Nat.card (Sylow 13 G) = 105 ∧ Nat.card (normalizer (P : Set G)) = 156 := by
  have h := actual_incidence_conditions 3 (by decide : 2 < 16380) hG
    (by decide : 16380 = 13 * 1260) (by decide) hns P
  have ht : ∀ r ∈ (1260 : ℕ).divisors, primeSylowIncidenceConditions 3 16380 13 r → r = 105 := by decide +kernel
  have hr := ht _ h.2.2.1 h.2.2.2
  exact ⟨h.1, hr, h.2.1.trans (by rw [hr])⟩

theorem involutions_conj (hG : Nat.card G = 16380) {t u : G} (ht : orderOf t = 2) (hu : orderOf u = 2) :
    IsConj t u := by
  let T : Sylow 2 G := default
  obtain ⟨hT, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 4095) hG (by decide)
  exact isConj_of_orderOf_eq_two_of_noncentral_sylow_four T hT
    (noncentral_sylow_normalizer_of_simple T (by omega) (by omega)) ht hu

theorem fixed_unique (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) (P : Sylow 13 G)
    {t : G} (ht : orderOf t = 2) (hc : t ∈ centralizer (P : Set G)) :
    ∀ Q : Sylow 13 G, t • Q = Q → Q = P := by
  obtain ⟨hP, hr, _⟩ := thirteen hG hns P
  have hne : t ≠ 1 := by rintro rfl; simp at ht
  have hpow : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 13) hne (by rw [hr]; decide)
  have hm := card_fixedBy_sylow_modEq_one_of_centralizes P hP hc
  have h4 := simple_involution_card_fixedBy_modEq_four (X := Sylow 13 G) (by rw [hG]; decide) hpow
  change Nat.card (fixedBy (Sylow 13 G) t) ≡ Nat.card (Sylow 13 G) [MOD 4] at h4
  rw [hr] at hlt h4
  change Nat.card (fixedBy (Sylow 13 G) t) % 13 = 1 % 13 at hm
  change Nat.card (fixedBy (Sylow 13 G) t) % 4 = 105 % 4 at h4
  have hcand : Nat.card (fixedBy (Sylow 13 G) t) = 1 ∨ Nat.card (fixedBy (Sylow 13 G) t) = 53 := by omega
  have hone : Nat.card (fixedBy (Sylow 13 G) t) = 1 := hcand.resolve_right (by
    intro h53
    have hall (Q : Sylow 13 G) (hQ : Q ∈ fixedBy (Sylow 13 G) t) : t ∈ centralizer (Q : Set G) := by
      have hN := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ)
      rcases involution_centralizes_or_inverts_prime_subgroup Q.toSubgroup (thirteen hG hns Q).1 hpow hN with h | h
      · exact h
      · have hu := card_fixedBy_sylow_le_of_inverts Q (thirteen hG hns Q).1 (by decide) h
        rw [hr] at hu
        omega
    have hd := card_fixedBy_dvd_card_of_centralizes P hc hall
    exact (by decide : ¬ 53 ∣ 16380) (h53 ▸ hG ▸ hd))
  let : Subsingleton (fixedBy (Sylow 13 G) t) := Finite.card_le_one_iff_subsingleton.mp hone.le
  intro Q hQ
  have hfix := Sylow.smul_eq_iff_mem_normalizer.mpr (centralizer_le_normalizer _ hc)
  exact congrArg Subtype.val (Subsingleton.elim (⟨Q, hQ⟩ : fixedBy (Sylow 13 G) t) ⟨P, hfix⟩)

end Erdos1160.Order16380
