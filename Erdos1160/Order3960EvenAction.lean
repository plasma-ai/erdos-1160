module

public import Erdos1160.Order3960SylowEleven
import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors

/-!
# Parity of the Sylow eleven action at order 3960
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

private theorem sign_eleven_four_cycles {X : Type*} [Fintype X] [DecidableEq X]
    (u : Perm X) (hX : Fintype.card X = 45) (hu : u ^ 4 = 1)
    (hfix : Fintype.card (Function.fixedPoints u) = 1)
    (hsq : Fintype.card (Function.fixedPoints ((u ^ 2 : Perm X) : X → X)) = 1) : Perm.sign u = -1 := by
  have hset : (u ^ 2).support = u.support := by
    apply Finset.eq_of_subset_of_card_le (Perm.support_pow_le u 2)
    rw [Perm.card_fixedPoints, Perm.sum_cycleType, hX] at hfix hsq
    omega
  have htype : u.cycleType = Multiset.replicate u.cycleType.card 4 := by
    apply Multiset.eq_replicate.mpr
    refine ⟨rfl, ?_⟩
    intro k hk
    have hdiv := (Perm.dvd_of_mem_cycleType hk).trans (orderOf_dvd_of_pow_eq_one hu)
    have hle := Perm.two_le_of_mem_cycleType hk
    have hcases : k = 2 ∨ k = 4 := by
      have hh := Nat.le_of_dvd (by decide : 0 < 4) hdiv
      interval_cases k <;> simp_all
    apply hcases.resolve_left
    intro hn
    obtain ⟨c, v, he, hd, hc, hcard⟩ := Perm.mem_cycleType_iff.mp hk
    have hco : orderOf c = 2 := hc.orderOf.trans (hcard.trans hn)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.support.card by omega)
    have hvx := (Perm.disjoint_iff_eq_or_eq.mp hd x).resolve_left (Perm.mem_support.mp hx)
    have hux : x ∈ u.support := by simpa [he, Perm.mem_support, Perm.mul_apply, hvx] using hx
    have hux2 : x ∈ (u ^ 2).support := hset.symm ▸ hux
    apply Perm.mem_support.mp hux2
    have hc2 : c ^ 2 = 1 := hco ▸ pow_orderOf_eq_one c
    rw [he, hd.commute.mul_pow, hc2, one_mul]
    exact Perm.pow_apply_eq_self_of_apply_eq_self hvx _
  rw [Perm.sign_of_cycleType_eq_replicate (by decide : 0 < 4) htype, hX, hfix]
  decide

/-- A Sylow eleven normalizer of order 88 in a hypothetical simple group of order 3960
contains no element of order four. Its square would fix one point of the action on
45 Sylow subgroups, forcing eleven disjoint four-cycles. -/
theorem order3960_no_four_in_eleven_normalizer (G : FiniteGrp.{0}) [IsSimpleGroup G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 3960) (hn : ¬ Group.IsSolvable G)
    (P : Sylow 11 G) (u : G) (huN : u ∈ normalizer (P : Set G)) : orderOf u ≠ 4 := by
  classical
  intro hu
  obtain ⟨hp, h45, h88⟩ := order3960_simple_sylow_eleven G hG hn P
  let N := normalizer (P : Set G)
  let α := P.toSubgroup.normalizerMonoidHom
  let y : N := ⟨u, huN⟩
  obtain ⟨hm, hd, _⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hp
  rw [h88] at hm
  have hdiv : Nat.card α.range ∣ 2 := Nat.dvd_gcd hd (show Nat.card α.range ∣ 88 from hm ▸ dvd_mul_left _ _)
  have hy : (α.rangeRestrict y) ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard (α.rangeRestrict y)).trans hdiv)
  have hy' : α (y ^ 2) = 1 := (map_pow α y 2).trans (congrArg Subtype.val hy)
  have hcentral : u ^ 2 ∈ centralizer (P : Set G) := by
    have hker := MonoidHom.mem_ker.mpr hy'
    change y ^ 2 ∈ P.toSubgroup.normalizerMonoidHom.ker at hker
    rwa [Subgroup.normalizerMonoidHom_ker] at hker
  let X := Sylow 11 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hX : Fintype.card X = 45 := Nat.card_eq_fintype_card.symm.trans h45
  have hu4 : u ^ 4 = 1 := hu ▸ pow_orderOf_eq_one u
  have hv2 : (u ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hu4
  have hne : u ^ 2 ≠ 1 := fun h => (by decide : ¬ 4 ∣ 2)
    (hu ▸ orderOf_dvd_of_pow_eq_one h)
  have h11 := card_fixedBy_sylow_modEq_one_of_centralizes P hp hcentral
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 11) hne (by rw [h45]; decide)
  have h4 := card_fixedPoints_modEq_four_of_sign_eq_one (f (u ^ 2))
    (by rw [← map_pow, hv2, map_one])
    (sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f (u ^ 2))
  let k := Nat.card (fixedBy X (u ^ 2))
  change k % 11 = 1 % 11 at h11
  change k < Nat.card X at hlt
  rw [show Nat.card X = 45 from h45] at hlt
  rw [← Nat.card_eq_fintype_card, hX] at h4
  change k % 4 = 45 % 4 at h4
  have hk : k = 1 := by omega
  have hsq : Fintype.card (Function.fixedPoints ((f u ^ 2 : Perm X) : X → X)) = 1 := by
    rw [← map_pow, ← Nat.card_eq_fintype_card]
    exact hk
  have hfix : Fintype.card (Function.fixedPoints (f u)) = 1 := by
    have hpos : 0 < Fintype.card (Function.fixedPoints (f u)) :=
      Fintype.card_pos_iff.mpr ⟨⟨P, Sylow.smul_eq_iff_mem_normalizer.mpr huN⟩⟩
    have hle := Finset.card_le_card (Perm.support_pow_le (f u) 2)
    rw [Perm.card_fixedPoints, Perm.sum_cycleType, hX] at hpos hsq ⊢
    omega
  have hh := sign_eleven_four_cycles (f u) hX
    (by rw [← map_pow, hu4, map_one]) hfix hsq
  rw [sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f u] at hh
  exact (by decide : (1 : ℤˣ) ≠ -1) hh

end Erdos1160
