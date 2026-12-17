module

public import Erdos1160.Order14784Fusion
public import Erdos1160.SeedFourteenLastProperRows
import Erdos1160.Order1232Count
import Erdos1160.OrderOneThousandFiftySixSylow
import Erdos1160.OrderFiveHundredTwentyEightSylow
import Mathlib.GroupTheory.Nilpotent

public section

open Subgroup Erdos1160.SeedThirteen

namespace Erdos1160.Order14784

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance centralizerPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance centralizerPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem false_of_simple (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 14784)
    (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let P : Sylow 11 G := default
  obtain ⟨hP, hN, hC⟩ := eleven_data G hG hns P
  let C := centralizer (P : Set G)
  let D : Sylow 2 C := default
  have hD : Nat.card D = 4 := (sylow_card_index_of_card_eq_prime_pow_mul D
    (a := 2) (k := 33) hC (by decide)).1
  let U := D.toSubgroup.map C.subtype
  have hU : Nat.card U = 4 := (card_map_of_injective C.subtype_injective).trans hD
  obtain ⟨T, hT, hUT⟩ := Sylow.exists_subgroup_card_pow_prime_le 2 (n := 2) (m := 4)
    (by rw [hG]; decide) U hU (by decide)
  change Nat.card T = 16 at hT
  let R := U.subgroupOf T
  have hR : Nat.card R = 4 := (Nat.card_congr (subgroupOfEquivOfLe hUT).toEquiv).trans hU
  have hRi : R.index = 4 := by rw [R.index_eq_card_div, hR, hT]
  have hbot : R.normalCore ≠ ⊥ := by
    intro he
    have hd := card_core_quotient_dvd_factorial R
    rw [← index_eq_card, he, index_bot, hT, hRi] at hd
    exact (by decide : ¬ 16 ∣ Nat.factorial 4) hd
  let : Group.IsNilpotent T := (IsPGroup.of_card (p := 2) (n := 4) hT).isNilpotent
  obtain ⟨w, hw⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hbot)
  let z : T := w.val
  have hz : z ∈ R.normalCore ⊓ center T := w.property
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
  have hTH : T ≤ H := by
    intro x hx
    exact mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mem_center_iff.mp hz.2 (⟨x,hx⟩ : T)))
  have hPH : P.toSubgroup ≤ H := by
    have hu : (z : G) ∈ U := R.normalCore_le hz.1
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
    exact (by decide : ¬ 16 ∣ 264) hd
  have hA : Nat.card A = 11 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hproper (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hcore, index_bot, hG] at hf
  have hlo : 11 ≤ H.index := by
    by_contra! he
    exact (by decide : ¬ 14784 ∣ Nat.factorial 10) (hf.trans (Nat.factorial_dvd_factorial (by omega)))
  have hcard : 14784 / H.index = Nat.card H := by
    rw [← hG, ← H.card_mul_index, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  have hq : Nat.card H / 11 = A.index := by
    have hh := A.toSubgroup.card_mul_index
    rw [hA] at hh
    rw [← hh, Nat.mul_div_cancel_left _ (by decide : 0 < 11)]
  have ht : ∀ i ∈ socleFactoredDivisors 14784, 11 ≤ i → 16 ∣ 14784 / i → 11 ∣ 14784 / i →
      (∃ r ∈ socleFactoredDivisors (14784 / i / 11), 1 < r ∧ r ≡ 1 [MOD 11]) →
      14784 / i = 1232 ∨ 14784 / i = 1056 ∨ 14784 / i = 528 := by decide +kernel
  have hloc := ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨hG ▸ H.index_dvd_card, by decide⟩) hlo (hcard ▸ hT ▸ card_dvd_of_le hTH)
    (hcard ▸ hP ▸ card_dvd_of_le hPH) ⟨_, by
      rw [socleFactoredDivisors_eq, hcard, hq]
      exact Nat.mem_divisors.mpr ⟨A.card_dvd_index, A.toSubgroup.index_ne_zero_of_finite⟩,
      hgt, card_sylow_modEq_one 11 H⟩
  rw [hcard] at hloc
  have hnormal : HasNormalPrime 11 (FiniteGrp.of H) := by
    rcases hloc with h | h | h
    · exact order1232_has_normal_eleven _ h
    · exact has_normal_eleven_of_card_one_thousand_fifty_six _ h
    · exact has_normal_eleven_of_card_five_hundred_twenty_eight _ h
  obtain ⟨Q, hn, hc⟩ := hnormal
  have hindex : ¬ 11 ∣ Q.index := by
    rw [Q.index_eq_card_div, hc]
    change ¬ 11 ∣ Nat.card H / 11
    rcases hloc with h | h | h <;> rw [h] <;> decide
  let V := (IsPGroup.of_card (p := 11) (n := 1) hc).toSylow hindex
  let : Unique (Sylow 11 H) := V.unique_of_normal hn
  exact hgt.not_ge (Nat.card_unique.le)

end Erdos1160.Order14784

namespace Erdos1160.SeedFourteen

theorem nonsolvable_le_14784 : gWith (fun G => ¬ Group.IsSolvable G) 14784 ≤ 1363065347897281984 := by
  have hz : {G : FiniteGrp.{0} | Nat.card G = 14784 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hg, hi⟩
    let : IsSimpleGroup G := hi
    apply Order14784.false_of_simple G hg
    intro hs
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hg] at hp
    have h := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 14784)
    omega
  simpa [gWith, hz] using nonsolvable_remaining_proper_14784

end Erdos1160.SeedFourteen
