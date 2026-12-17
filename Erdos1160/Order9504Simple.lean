module

public import Erdos1160.PrimeProductCentralizerDegree
public import Mathlib.GroupTheory.Subgroup.Simple
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.Order1680SimpleNormalizers

/-! # The centralizer obstruction to simple groups of order 9504 -/

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem false_of_order9504_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 9504) : False := by
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have hd := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 9504)
    omega
  let P : Sylow 11 G := default
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 9504) hG
    (by decide : 9504 = 11 * 864) (by decide) hns P
  have ht : ∀ r ∈ (864 : ℕ).divisors, primeSylowIncidenceConditions 3 9504 11 r → r = 144 := by
    decide +kernel
  rw [ht _ hr hcond] at hN
  change Nat.card (normalizer (P : Set G)) = 66 at hN
  obtain ⟨hm, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  let C := centralizer (P : Set G)
  let f := P.toSubgroup.normalizerMonoidHom
  change Nat.card C * Nat.card f.range = Nat.card (normalizer (P : Set G)) at hm
  change Nat.card f.range ∣ 10 at hd
  change 1 < Nat.card f.range at hlt
  rw [hN] at hm
  have hx : Nat.card f.range ∣ 66 := hm ▸ dvd_mul_left _ _
  have hx2 : Nat.card f.range ∣ 2 := Nat.dvd_gcd hx hd
  have h2 := ((Nat.dvd_prime Nat.prime_two).mp hx2).resolve_left (by omega)
  rw [h2] at hm
  have hC : Nat.card C = 33 := by omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := C) 3 (by rw [hC]; decide)
  let u : G := z
  have hu : orderOf u = 3 := (Subgroup.orderOf_coe z).trans hz
  have hune : u ≠ 1 := by intro he; simp [he] at hu
  let H := centralizer ({u} : Set G)
  have hPH : P.toSubgroup ≤ H := fun x hx =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp z.property x hx)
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
  obtain ⟨T,hT,hRT⟩ := Sylow.exists_subgroup_card_pow_succ (p := 3) (n := 1)
    (hG ▸ (by decide : 3 ^ (1 + 1) ∣ 9504)) (H := zpowers u) (by simpa using hR)
  have hcomm := isMulCommutative_iff.mp (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hT)
  have huT : u ∈ T := hRT (mem_zpowers u)
  have hTH : T ≤ H := fun x hx => mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (hcomm ⟨x,hx⟩ ⟨u,huT⟩))
  let A := P.subtype hPH
  let M := normalizer (A : Set H)
  have hA : Nat.card A = 11 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hrH : Nat.card (Sylow 11 H) ∈ (Nat.card H / 11).divisors := by
    have he := A.toSubgroup.card_mul_index
    rw [hA] at he
    rw [← he, Nat.mul_div_cancel_left _ (by decide : 0 < 11)]
    exact Nat.mem_divisors.mpr ⟨A.card_dvd_index, A.toSubgroup.index_ne_zero_of_finite⟩
  have hM : Nat.card M = Nat.card H / Nat.card (Sylow 11 H) := by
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
  have hi : 33 ≤ H.index := prime_product_le_centralizer_index (p := 11) (q := 3) (by decide) P hP hC z hz hproper
  have hsize : Nat.card H ≤ 288 := by
    have hh := Nat.mul_le_mul_left (Nat.card H) hi
    rw [H.card_mul_index,hG] at hh
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 33)).mpr hh
  change Nat.card T = 9 at hT
  have htest : ∀ d ∈ (9504 : ℕ).divisors, d ≤ 288 → 9 ∣ d → 11 ∣ d →
      ∀ r ∈ (d / 11).divisors, r ≡ 1 [MOD 11] → ¬ d / r ∣ 66 := by
    decide +kernel
  exact htest _ (Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card,by decide⟩)
    hsize (hT ▸ card_dvd_of_le hTH) (hP ▸ card_dvd_of_le hPH) _ hrH (card_sylow_modEq_one 11 H) hMd

theorem gWith_order9504_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 9504 = 0 := by
  have hz : {G : FiniteGrp.{0} | Nat.card G = 9504 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hs⟩
    let : IsSimpleGroup G := hs
    exact false_of_order9504_simple G hG
  simp [gWith, hz]

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order9504_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order9504_simple_eq_zero
