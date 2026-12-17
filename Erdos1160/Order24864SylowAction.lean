module

public import Erdos1160.FortyPointSylowMover
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.EvenInvolutionFixedPoints

/-! # Fixed points and generation in the degree-112 Sylow action -/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160.Order24864

local instance sylowActionThirtySeven : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem sylow_data {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hc : Nat.card G = 24864) (hns : ¬ Group.IsSolvable G) (P : Sylow 37 G) :
    Nat.card P = 37 ∧ Nat.card (Sylow 37 G) = 112 ∧ Nat.card (stabilizer G P) = 222 := by
  obtain ⟨hP,hN,hd,ht⟩ := actual_incidence_conditions (a := 672) 1
    (by decide : 2 < 24864) hc (by decide) (by decide) hns P
  have hh : ∀ r ∈ (672 : ℕ).divisors, primeSylowIncidenceConditions 1 24864 37 r → r = 112 :=
    by decide +kernel
  have hX := hh _ hd ht
  exact ⟨hP,hX,P.stabilizer_eq_normalizer ▸ (by simpa only [hX] using hN)⟩

theorem involution_fixed {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hc : Nat.card G = 24864) (hns : ¬ Group.IsSolvable G) {t : G} (ht : orderOf t = 2) :
    Nat.card (fixedBy (Sylow 37 G) t) = 0 ∨ Nat.card (fixedBy (Sylow 37 G) t) = 4 := by
  classical
  let X := Sylow 37 G
  let : Fintype X := Fintype.ofFinite _
  let f := toPermHom G X
  let B := fixedBy X t
  have hX : Nat.card X = 112 := (sylow_data hc hns default).2.1
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hne : t ≠ 1 := by rintro rfl; simp at ht
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 37) hne (by rw [hX]; decide)
  have hmod := card_fixedPoints_modEq_four_of_sign_eq_one (f t)
    (by rw [← map_pow, ht2, map_one]) (sign_eq_one_of_simple_of_two_lt_card (by rw [hc]; decide) f t)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hX] at hmod
  change Nat.card B % 4 = 112 % 4 at hmod
  by_cases hz : Nat.card B = 0
  · exact Or.inl hz
  right
  obtain ⟨⟨P,hP⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hz)).1
  have hn := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hP)
  have hp := (sylow_data hc hns P).1
  rcases involution_centralizes_or_inverts_prime_subgroup P.toSubgroup hp ht2 hn with h | h
  · have hcon := card_fixedBy_sylow_modEq_one_of_centralizes P hp h
    change Nat.card B % 37 = 1 % 37 at hcon
    change Nat.card B < Nat.card X at hlt
    rw [hX] at hlt
    change Nat.card B = 4
    omega
  · have hle := card_fixedBy_sylow_le_of_inverts P hp (by decide) h
    change Nat.card B ≤ 1 + (Nat.card X - 1) / 37 at hle
    rw [hX] at hle
    change Nat.card B = 4
    omega

theorem sup_mover_eq_top {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 24864) (P : Sylow 37 G) (hP : Nat.card P = 37)
    (t : G) (ht : t ∉ normalizer (P : Set G)) : P.toSubgroup ⊔ zpowers t = ⊤ := by
  let H := P.toSubgroup ⊔ zpowers t
  by_contra hne
  have hPH : P.toSubgroup ≤ H := le_sup_left
  let R := P.subtype hPH
  have hR : Nat.card R = 37 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hi := R.card_mul_index
  rw [hR] at hi
  have hdiv : R.index ∣ 672 := by
    refine ⟨H.index, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 37) ?_⟩
    rw [← Nat.mul_assoc, hi, H.card_mul_index, hg]
  have hd := R.card_dvd_index.trans hdiv
  have hr := (show ∀ r ∈ (672 : ℕ).divisors, r ≡ 1 [MOD 37] → r = 1 ∨ r = 112 by decide +kernel)
    _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 37 H)
  have hone : Nat.card (Sylow 37 H) = 1 := hr.resolve_right (by
    intro he
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite) R.card_dvd_index
    rw [he] at hle
    have hsmall := card_lt_of_factorial_index_bound (G := G) (k := 6) (b := 4144)
      (by rw [hg]; decide) (by rw [hg]; decide) H hne
    omega)
  let : Subsingleton (Sylow 37 H) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : R.toSubgroup.Normal := R.normal_of_subsingleton
  have htop : (normalizer (P : Set G)).subgroupOf H = ⊤ :=
    (subgroupOf_normalizer_eq hPH).trans R.toSubgroup.normalizer_eq_top
  have htm : t ∈ H := (show zpowers t ≤ H from le_sup_right) (mem_zpowers _)
  exact ht (show (⟨t,htm⟩ : H) ∈ (normalizer (P : Set G)).subgroupOf H from htop ▸ mem_top _)

end Erdos1160.Order24864
