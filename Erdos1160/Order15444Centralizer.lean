module

public import Erdos1160.SeedFourteenUncommonProperRows
import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.PrimeSylowNormalizerIncidence
import Mathlib.GroupTheory.Nilpotent

public section

open Subgroup
open Erdos1160.SeedThirteen

namespace Erdos1160.Order15444

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance centralizerPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance centralizerPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem centralizer_data (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15444)
    (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ Nat.card (normalizer (P : Set G)) = 198 ∧ Nat.card (centralizer (P : Set G)) = 99 := by
  have h := actual_incidence_conditions 4 (by decide : 2 < 15444) hG
    (by decide : 15444 = 11 * 1404) (by decide) hns P
  have ht : ∀ d ∈ socleFactoredDivisors 1404, primeSylowIncidenceConditions 4 15444 11 d →
      d = 78 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  have hn : Nat.card (normalizer (P : Set G)) = 198 := by rw [h.2.1, ht _ h.2.2.1 h.2.2.2]
  obtain ⟨hm, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P h.1
  rw [hn] at hm
  let f := P.toSubgroup.normalizerMonoidHom
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = 198 at hm
  have h198 : Nat.card f.range ∣ 198 := hm ▸ dvd_mul_left _ _
  have h2 : Nat.card f.range ∣ 2 := Nat.dvd_gcd h198 hd
  have htwo := ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left (by change 1 < Nat.card f.range at hlt; omega)
  rw [htwo] at hm
  exact ⟨h.1, hn, by omega⟩

/-- The centralizer of a nonidentity element of a Sylow three subgroup contains both full Sylows. -/
theorem exists_subgroup (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15444)
    (hns : ¬ Group.IsSolvable G) : ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index = 13 := by
  classical
  let P : Sylow 11 G := default
  obtain ⟨hP, hN, hC⟩ := centralizer_data G hG hns P
  let C := centralizer (P : Set G)
  let D : Sylow 3 C := default
  have hD : Nat.card D = 9 := (sylow_card_index_of_card_eq_prime_pow_mul D
    (a := 2) (k := 11) hC (by decide)).1
  let U := D.toSubgroup.map C.subtype
  have hU : Nat.card U = 9 := (card_map_of_injective C.subtype_injective).trans hD
  obtain ⟨T, hUT⟩ := (D.isPGroup'.map C.subtype).exists_le_sylow
  have hT : Nat.card T = 27 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3)
    (k := 572) hG (by decide)).1
  let R := U.subgroupOf T.toSubgroup
  have hR : Nat.card R = 9 := (Nat.card_congr (subgroupOfEquivOfLe hUT).toEquiv).trans hU
  let : R.Normal := normal_of_index_eq_minFac_card (by rw [R.index_eq_card_div, hR, hT]; decide +kernel)
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  have hbot : R ≠ ⊥ := R.one_lt_card_iff_ne_bot.mp (by rw [hR]; decide)
  obtain ⟨w, hw⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hbot)
  let z : T := w.val
  have hz : z ∈ R ⊓ center T := w.property
  have hzG : (z : G) ≠ 1 := fun he => hw (Subtype.ext (Subtype.ext he))
  let H := centralizer ({(z : G)} : Set G)
  have hproper : H ≠ ⊤ := by
    intro ht
    have hcen : center G = ⊥ := by
      apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center G)).resolve_right
      intro he
      let : IsMulCommutative G := center_eq_top_iff.mp he
      exact hns inferInstance
    have hzcen : (z : G) ∈ center G := mem_center_iff.mpr fun g =>
      mem_centralizer_singleton_iff.mp (show g ∈ H from ht ▸ mem_top _)
    exact hzG (mem_bot.mp (hcen ▸ hzcen))
  have hTH : T.toSubgroup ≤ H := by
    intro x hx
    exact mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mem_center_iff.mp hz.2 (⟨x,hx⟩ : T)))
  have hPH : P.toSubgroup ≤ H := by
    have hu : (z : G) ∈ U := hz.1
    obtain ⟨w, _, hw⟩ := hu
    have hzc : (z : G) ∈ C := hw ▸ w.property
    exact fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hzc x hx)
  let A := P.subtype hPH
  have hgt : 1 < Nat.card (Sylow 11 H) := by
    by_contra! he
    let : Subsingleton (Sylow 11 H) := Finite.card_le_one_iff_subsingleton.mp he
    have hHN : H ≤ normalizer (P : Set G) :=
      (normal_subgroupOf_iff_le_normalizer hPH).mp A.normal_of_subsingleton
    have hd := card_dvd_of_le (hTH.trans hHN)
    rw [hT, hN] at hd
    exact (by decide : ¬ 27 ∣ 198) hd
  have hA : Nat.card A = 11 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hproper (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hcore, index_bot, hG] at hf
  have hlo : 13 ≤ H.index := by
    by_contra! he
    exact (by decide : ¬ 15444 ∣ Nat.factorial 12) (hf.trans (Nat.factorial_dvd_factorial (by omega)))
  have hcard : 15444 / H.index = Nat.card H := by
    rw [← hG, ← H.card_mul_index, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have hq : Nat.card H / 11 = A.index := by
    have hh := A.toSubgroup.card_mul_index
    rw [hA] at hh
    rw [← hh, Nat.mul_div_cancel_left _ (by decide : 0 < 11)]
  have ht : ∀ i ∈ socleFactoredDivisors 15444, 13 ≤ i → 27 ∣ 15444 / i → 11 ∣ 15444 / i →
      (∃ r ∈ socleFactoredDivisors (15444 / i / 11), 1 < r ∧ r ≡ 1 [MOD 11]) → i = 13 := by decide +kernel
  refine ⟨H, hproper, ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨hG ▸ H.index_dvd_card, by decide⟩) hlo (hcard ▸ hT ▸ card_dvd_of_le hTH)
    (hcard ▸ hP ▸ card_dvd_of_le hPH) ⟨_, ?_, hgt, card_sylow_modEq_one 11 H⟩⟩
  rw [socleFactoredDivisors_eq, hcard, hq]
  exact Nat.mem_divisors.mpr ⟨A.card_dvd_index, A.toSubgroup.index_ne_zero_of_finite⟩

end Erdos1160.Order15444
