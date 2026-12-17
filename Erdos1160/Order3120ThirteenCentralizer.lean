module

public import Erdos1160.Order3120OrbitInversion
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.GroupTheory.Solvable
import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.Order3648Reflection
import all Erdos1160.Order1560Normalizers
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.OrderOneThousandEightInvolutionIncidence

/-!
# The self-centralizing Sylow thirteen subgroup at order 3120
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

private theorem fixed_four_of_order3120_involution {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 13)] (hG : Nat.card G = 3120) (P : Sylow 13 G) (hp : Nat.card P = 13)
    (hc : Nat.card (Sylow 13 G) = 40) {t : G} (ht : orderOf t = 2)
    (hN : t ∈ normalizer (P : Set G)) :
    InvertsSubgroup t P.toSubgroup ∧ Nat.card (fixedBy (Sylow 13 G) t) = 4 := by
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hm := simple_fixedBy_mod_four (X := Sylow 13 G) (by rw [hG]; decide) ht2
  change Nat.card (fixedBy (Sylow 13 G) t) % 4 = _ at hm
  rw [hc] at hm
  have hne : t ≠ 1 := fun h => (by decide : 2 ≠ 1) (ht.symm.trans (h ▸ orderOf_one))
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 13) hne (by rw [hc]; decide)
  rw [hc] at hlt
  have hi := (involution_centralizes_or_inverts_prime_subgroup P.toSubgroup hp ht2 hN).resolve_left fun h => by
    have h13 := card_fixedBy_sylow_modEq_one_of_centralizes P hp h
    change Nat.card (fixedBy (Sylow 13 G) t) % 13 = 1 % 13 at h13
    omega
  have hle := card_fixedBy_sylow_le_of_inverts P hp (by decide) hi
  rw [hc] at hle
  let : Nonempty (fixedBy (Sylow 13 G) t) := ⟨⟨P, mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr hN)⟩⟩
  have hpos := Nat.card_pos (α := fixedBy (Sylow 13 G) t)
  exact ⟨hi, by omega⟩

private theorem no_three_in_order3120_centralizer (G : FiniteGrp.{0}) [IsSimpleGroup G]
    [Fact (Nat.Prime 13)] (hG : Nat.card G = 3120) (hn : ¬ Group.IsSolvable G)
    (P : Sylow 13 G) (hp : Nat.card P = 13) (hc : Nat.card (Sylow 13 G) = 40)
    (h78 : Nat.card (normalizer (P : Set G)) = 78) : ¬ 3 ∣ Nat.card (centralizer (P : Set G)) := by
  classical
  intro h3
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let C := centralizer (P : Set G)
  let H := normalizer (P : Set G)
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := C) 3 h3
  let y : G := u
  have hy : orderOf y = 3 := (Subgroup.orderOf_coe u).trans hu
  let R : Sylow 3 G := Sylow.ofCard (zpowers y) (by rw [Nat.card_zpowers, hy, hG]; decide +kernel)
  have hR : Nat.card R = 3 := (Nat.card_zpowers y).trans hy
  have hRle : R.toSubgroup ≤ H := zpowers_le.mpr (centralizer_le_normalizer _ u.property)
  have hset : fixedPoints R.toSubgroup (Sylow 13 G) = fixedBy (Sylow 13 G) y :=
    fixedPoints_zpowers_eq_fixedBy y
  have h13 := card_fixedBy_sylow_modEq_one_of_centralizes P hp u.property
  change Nat.card (fixedBy (Sylow 13 G) y) % 13 = 1 % 13 at h13
  have hm := R.isPGroup'.card_modEq_card_fixedPoints (Sylow 13 G)
  rw [hset, hc] at hm
  have hne : y ≠ 1 := fun h => (by decide : 3 ≠ 1) (hy.symm.trans (h ▸ orderOf_one))
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 13) hne (by rw [hc]; decide)
  rw [hc] at hlt
  change 40 % 3 = Nat.card (fixedBy (Sylow 13 G) y) % 3 at hm
  have hfix : Nat.card (fixedPoints R.toSubgroup (Sylow 13 G)) = 1 := by rw [hset]; omega
  have hNH := normalizer_of_sylow_three_le_of_unique_fixed_point P R.toSubgroup hRle hfix
  let N := normalizer (R : Set G)
  let A := R.toSubgroup.normalizerMonoidHom.range
  have hdN : Nat.card N ∣ 78 := h78 ▸ card_dvd_of_le hNH
  obtain ⟨hprod, hdiv, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hn R hR
  have hi : Nat.card A = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (by omega)
  change Nat.card (centralizer (R : Set G)) * Nat.card A = Nat.card N at hprod
  rw [hi] at hprod
  have h2 : 2 ∣ Nat.card N := hprod ▸ dvd_mul_left _ _
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 h2
  let t : G := v
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe v).trans hv
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hnot : t ∉ centralizer (R : Set G) := by
    intro htC
    have h2C : 2 ∣ Nat.card (centralizer (R : Set G)) := ht ▸ (centralizer _).orderOf_dvd_natCard htC
    have hfour : 4 ∣ Nat.card N := hprod ▸ Nat.mul_dvd_mul h2C (dvd_rfl : 2 ∣ 2)
    exact (by decide : ¬ 4 ∣ 78) (hfour.trans hdN)
  have hiR := (involution_centralizes_or_inverts_prime_subgroup R.toSubgroup hR ht2 v.property).resolve_left hnot
  obtain ⟨hiP, h4⟩ := fixed_four_of_order3120_involution hG P hp hc ht (hNH v.property)
  exact order3120_no_simultaneous_inversion P hp hc hiP ht2 h4 hy u.property (hiR y (mem_zpowers y))

/-- The 40 Sylow thirteen subgroups have self-centralizing order thirteen, with
normalizer order 78 inducing all six quadratic-residue automorphisms. -/
theorem order3120_simple_thirteen (G : FiniteGrp.{0}) [IsSimpleGroup G] [Fact (Nat.Prime 13)]
    (hG : Nat.card G = 3120) (hn : ¬ Group.IsSolvable G) (P : Sylow 13 G) :
    Nat.card P = 13 ∧ Nat.card (Sylow 13 G) = 40 ∧ Nat.card (normalizer (P : Set G)) = 78 ∧
      Nat.card (centralizer (P : Set G)) = 13 ∧ Nat.card P.toSubgroup.normalizerMonoidHom.range = 6 := by
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  obtain ⟨hp, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 240 := hidx ▸ P.card_dvd_index
  have har : ∀ n ∈ (240 : ℕ).divisors, n ≡ 1 [MOD 13] → n = 1 ∨ n = 40 := by decide +kernel
  have hc := (har _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 13 G)).resolve_left
    (false_of_unique_prime_sylow hn P hp)
  have hN : Nat.card N = 78 := by
    have hh := N.card_mul_index
    rw [show N.index = 40 from P.card_eq_index_normalizer.symm.trans hc, hG] at hh
    omega
  have h2 : ¬ 2 ∣ Nat.card C := by
    intro h
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 h
    have ht := (Subgroup.orderOf_coe v).trans hv
    have h4 := (fixed_four_of_order3120_involution hG P hp hc ht (centralizer_le_normalizer _ v.property)).2
    have hh := card_fixedBy_sylow_modEq_one_of_centralizes P hp v.property
    change Nat.card (fixedBy (Sylow 13 G) (v : G)) % 13 = 1 % 13 at hh
    rw [h4] at hh
    omega
  have h3 := no_three_in_order3120_centralizer G hG hn P hp hc hN
  obtain ⟨hm, _, _⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hp
  rw [hN] at hm
  have hCdiv : Nat.card C ∣ 78 := hm ▸ dvd_mul_right _ _
  let : IsCyclic P := isCyclic_of_prime_card hp
  let : IsMulCommutative P := IsCyclic.isMulCommutative
  have hp' : Nat.card P = 13 := hp
  have h13 : 13 ∣ Nat.card C := hp' ▸ card_dvd_of_le P.toSubgroup.le_centralizer
  have htest : ∀ d ∈ (78 : ℕ).divisors, 13 ∣ d → ¬ 2 ∣ d → ¬ 3 ∣ d → d = 13 := by decide +kernel
  have hC := htest _ (Nat.mem_divisors.mpr ⟨hCdiv, by decide⟩) h13 h2 h3
  change Nat.card C * Nat.card P.toSubgroup.normalizerMonoidHom.range = 78 at hm
  rw [hC] at hm
  exact ⟨hp, hc, hN, hC, by omega⟩

end Erdos1160
