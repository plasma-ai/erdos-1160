module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Subgroup.Simple
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.Order1680SimpleNormalizers

/-! # The centralizer obstruction to simple groups of order 12240 -/

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

local instance order12240PrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance order12240PrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem false_of_order12240_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12240) : False := by
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have hd := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 12240)
    omega
  let P : Sylow 17 G := default
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 12240) hG
    (by decide : 12240 = 17 * 720) (by decide) hns P
  have ht : ∀ r ∈ (720 : ℕ).divisors, primeSylowIncidenceConditions 3 12240 17 r → r = 120 := by
    decide +kernel
  rw [ht _ hr hcond] at hN
  change Nat.card (normalizer (P : Set G)) = 102 at hN
  obtain ⟨hm, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  let C := centralizer (P : Set G)
  let f := P.toSubgroup.normalizerMonoidHom
  change Nat.card C * Nat.card f.range = Nat.card (normalizer (P : Set G)) at hm
  change Nat.card f.range ∣ 16 at hd
  change 1 < Nat.card f.range at hlt
  rw [hN] at hm
  have hx : Nat.card f.range ∣ 102 := hm ▸ dvd_mul_left _ _
  have hx2 : Nat.card f.range ∣ 2 := Nat.dvd_gcd hx hd
  have h2 := ((Nat.dvd_prime Nat.prime_two).mp hx2).resolve_left (by omega)
  rw [h2] at hm
  have hC : Nat.card C = 51 := by omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := C) 3 (by rw [hC]; decide)
  let u : G := z
  have hu : orderOf u = 3 := (Subgroup.orderOf_coe z).trans hz
  have hune : u ≠ 1 := by intro he; simp [he] at hu
  let H := centralizer ({u} : Set G)
  have hPH : P.toSubgroup ≤ H := fun x hx =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp z.property x hx)
  have huh : u ∈ H := mem_centralizer_singleton_iff.mpr rfl
  have hproper : H ≠ ⊤ := by
    intro ht
    have hcenter : center G = ⊥ := by
      apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_right
      intro he
      let : IsMulCommutative G := center_eq_top_iff.mp he
      exact hns inferInstance
    have hc : u ∈ center G := mem_center_iff.mpr fun x =>
      mem_centralizer_singleton_iff.mp (show x ∈ H from ht ▸ mem_top _)
    exact hune (mem_bot.mp (hcenter ▸ hc))
  have hR : Nat.card (zpowers u) = 3 := (Nat.card_zpowers _).trans hu
  have hpow : IsPGroup 3 (zpowers u) := IsPGroup.of_card (n := 1) (by simpa using hR)
  obtain ⟨T, hRT⟩ := hpow.exists_le_sylow
  have hT : Nat.card T = 9 := (sylow_card_index_of_card_eq_prime_pow_mul T
    (a := 2) (k := 1360) hG (by decide)).1
  have hcomm := isMulCommutative_iff.mp (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hT)
  have huT : u ∈ T.toSubgroup := hRT (mem_zpowers u)
  have hTH : T.toSubgroup ≤ H := fun x hx => mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (hcomm ⟨x, hx⟩ ⟨u, huT⟩))
  let A := P.subtype hPH
  let M := normalizer (A : Set H)
  have hA : Nat.card A = 17 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hrH : Nat.card (Sylow 17 H) ∈ (Nat.card H / 17).divisors := by
    have he := A.toSubgroup.card_mul_index
    rw [hA] at he
    rw [← he, Nat.mul_div_cancel_left _ (by decide : 0 < 17)]
    exact Nat.mem_divisors.mpr ⟨A.card_dvd_index, A.toSubgroup.index_ne_zero_of_finite⟩
  have hM : Nat.card M = Nat.card H / Nat.card (Sylow 17 H) := by
    have he := M.card_mul_index
    rw [← A.card_eq_index_normalizer] at he
    rw [← he, Nat.mul_div_cancel _ Nat.card_pos]
  have hmapA : A.toSubgroup.map H.subtype = P.toSubgroup :=
    map_subgroupOf_eq_of_le hPH
  have hmapM : M.map H.subtype ≤ normalizer (P : Set G) := by
    rw [← P.coe_coe, ← hmapA]
    exact le_normalizer_map H.subtype
  have hMd := card_dvd_of_le hmapM
  rw [card_map_of_injective H.subtype_injective, hN, hM] at hMd
  let w : H := ⟨u, huh⟩
  have hw : w ∈ M := centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun x _ =>
    Subtype.ext (mem_centralizer_singleton_iff.mp x.property))
  have hw3 : orderOf w = 3 := (Subgroup.orderOf_coe w).symm.trans hu
  have h3 := M.orderOf_dvd_natCard hw
  rw [hw3, hM] at h3
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hproper (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hcore, index_bot, hG] at hf
  have hi : 17 ≤ H.index := by
    by_contra! he
    exact (by decide : ¬ 12240 ∣ Nat.factorial 16) (hf.trans (Nat.factorial_dvd_factorial (by omega)))
  have hsize : Nat.card H ≤ 720 := by
    have hh := Nat.mul_le_mul_left (Nat.card H) hi
    rw [H.card_mul_index, hG] at hh
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 17)).mpr hh
  have htest : ∀ d ∈ (12240 : ℕ).divisors, d ≤ 720 → 9 ∣ d →
      ∀ r ∈ (d / 17).divisors, r ≡ 1 [MOD 17] → d / r ∣ 102 → 3 ∣ d / r → False := by
    decide +kernel
  exact htest _ (Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩)
    hsize (hT ▸ card_dvd_of_le hTH) _ hrH (card_sylow_modEq_one 17 H) hMd h3

theorem gWith_order12240_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 12240 = 0 := by
  have hz : {G : FiniteGrp.{0} | Nat.card G = 12240 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hs⟩
    let : IsSimpleGroup G := hs
    exact false_of_order12240_simple G hG
  simp [gWith, hz]

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order12240_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order12240_simple_eq_zero
