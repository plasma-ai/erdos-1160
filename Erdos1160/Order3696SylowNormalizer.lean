module

public import Erdos1160.Order3696SmallEleven
import Erdos1160.Order1232Count
import Erdos1160.OrderTwoHundredSixtyFourCore
import all Erdos1160.Order1716Sylow
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order3276And3672NormalPrimes
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow three normalizer in the degree-56 Sylow eleven action
-/

public section

open Subgroup MulAction

namespace Erdos1160

private theorem order3696_normalizer_card {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hG : Nat.card G = 3696) :
    Nat.card (normalizer (P : Set G)) = 3696 / Nat.card (Sylow p G) := by
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hG] at h
  rw [← h, Nat.mul_div_cancel _ Nat.card_pos]

private theorem order3696_sylow_three_count_dvd {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 11)] [Fact (Nat.Prime 3)] (hG : Nat.card G = 3696)
    (h56 : Nat.card (Sylow 11 G) = 56) : Nat.card (Sylow 3 G) ∣ 112 := by
  let P : Sylow 11 G := default
  have hP : Nat.card P = 11 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 336) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 66 := by rw [order3696_normalizer_card P hG, h56]
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hAut : Nat.card (MulAut P) = 10 := by rw [IsCyclic.card_mulAut, hP]; decide
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (hN.symm ▸ (by decide : 3 ∣ 66))
  let f := P.toSubgroup.normalizerMonoidHom
  have hf1 : f y = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 3 10)
    ((orderOf_map_dvd f y).trans (dvd_of_eq hy)) ((orderOf_dvd_natCard (f y)).trans (dvd_of_eq hAut)))
  have hyC : (y : G) ∈ centralizer (P : Set G) := by
    have hk : y ∈ P.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hf1
    rwa [Subgroup.normalizerMonoidHom_ker] at hk
  let L := zpowers (y : G)
  have hL := (Nat.card_zpowers (y : G)).trans ((Subgroup.orderOf_coe y).trans hy)
  let T : Sylow 3 G := Sylow.ofCard L (by rw [hL, hG]; decide +kernel)
  have hTN : (P : Subgroup G) ≤ normalizer (T : Set G) :=
    (Subgroup.le_centralizer_iff.mp (show L ≤ centralizer (P : Set G) from zpowers_le.mpr hyC)).trans
      (Subgroup.centralizer_le_normalizer _)
  have h11 : 11 ∣ Nat.card (normalizer (T : Set G)) := (dvd_of_eq hP.symm).trans (Subgroup.card_dvd_of_le hTN)
  have hboth : 11 * Nat.card (Sylow 3 G) ∣ 11 * 336 := by
    have hh := Nat.mul_dvd_mul h11 (dvd_refl (Nat.card (Sylow 3 G)))
    rw [T.card_eq_index_normalizer, Subgroup.card_mul_index, hG] at hh
    simpa only [T.card_eq_index_normalizer] using hh
  have hd336 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 11) hboth
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 1232) hG (by decide)).2
  exact Nat.dvd_gcd (hi ▸ T.card_dvd_index) hd336

private theorem order3696_normal_eleven_of_degree_three_le_seven (G : FiniteGrp.{0})
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 3696)
    (h : Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 7) : HasNormalPrime 11 G := by
  let P : Sylow 3 G := default
  let f := toPermHom G (Sylow 3 G)
  have hkn : f.ker ≤ normalizer (P : Set G) := by
    intro g hg
    exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun e : Equiv.Perm (Sylow 3 G) => e P)
      (MonoidHom.mem_ker.mp hg))
  have hd := Subgroup.card_dvd_of_le hkn
  rw [order3696_normalizer_card P hG] at hd
  have hsub : Nat.card f.ker ∣ 924 ∨ Nat.card f.ker ∣ 528 := by
    rcases h with ha | ha <;> rw [ha] at hd
    · exact Or.inl hd
    · exact Or.inr hd
  have hR := f.range.card_subgroup_dvd_card
  rw [Nat.card_perm] at hR
  have hsmall : ¬ 11 ∣ Nat.card f.range := by
    intro h11
    have bad := h11.trans hR
    rcases h with ha | ha <;> rw [ha] at bad
    · exact (by decide : ¬ 11 ∣ Nat.factorial 4) bad
    · exact (by decide : ¬ 11 ∣ Nat.factorial 7) bad
  have hd11 : 11 ∣ Nat.card f.ker * Nat.card f.range := by
    rw [Subgroup.card_ker_mul_card_range, hG]; decide
  exact order3696_normal_eleven_of_small_kernel G hG f.ker
    (((by decide : Nat.Prime 11).dvd_mul.mp hd11).resolve_right hsmall) hsub

private theorem order3696_false_of_degree_twenty_eight (G : FiniteGrp.{0}) [Fact (Nat.Prime 11)]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 3696) (h56 : Nat.card (Sylow 11 G) = 56)
    (h28 : Nat.card (Sylow 3 G) = 28) : False := by
  let T : Sylow 3 G := default
  let N := normalizer (T : Set G)
  have hN : Nat.card N = 132 := by rw [order3696_normalizer_card T hG, h28]
  obtain ⟨U, hn, hU⟩ : ∃ U : Subgroup N, U.Normal ∧ Nat.card U = 11 :=
    exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of N) hN
  let E := U.map N.subtype
  have hE : Nat.card E = 11 := (Subgroup.card_map_of_injective N.subtype_injective).trans hU
  let P : Sylow 11 G := Sylow.ofCard E (by rw [hE, hG]; decide +kernel)
  have hNP : N ≤ normalizer (P : Set G) := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer (show E ≤ N from Subgroup.map_subtype_le U)).mp
    change ((U.map N.subtype).comap N.subtype).Normal
    rwa [Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
  have hle := Subgroup.card_le_of_le hNP
  rw [hN, order3696_normalizer_card P hG, h56] at hle
  omega

/-- Degree 56 forces a normal Sylow eleven by the action on the Sylow threes. -/
theorem order3696_normal_eleven_of_degree_fifty_six (G : FiniteGrp.{0})
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 3696) (h56 : Nat.card (Sylow 11 G) = 56) :
    HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let T : Sylow 3 G := default
  obtain ⟨hT, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 1232) hG (by decide)
  have hd := order3696_sylow_three_count_dvd hG h56
  have test : ∀ d ∈ (112 : ℕ).divisors, d ≡ 1 [MOD 3] →
      d = 1 ∨ (d = 4 ∨ d = 7) ∨ d = 28 ∨ (3696 / d).Coprime (3 - 1) := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 3 G) with h | h | h | h
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : T.toSubgroup.Normal := T.normal_of_subsingleton
    exact lift_normal_prime_of_quotient hG T.toSubgroup hT (by decide) (by decide +kernel)
      order1232_has_normal_eleven
  · exact order3696_normal_eleven_of_degree_three_le_seven G hG h
  · exact (order3696_false_of_degree_twenty_eight G hG h56 h).elim
  · have hcent := prime_sylow_normalizer_le_centralizer_of_coprime T hT
      ((order3696_normalizer_card T hG).symm ▸ h)
    let K := (MonoidHom.transferSylow T hcent).ker
    have hK : Nat.card K = 1232 := (MonoidHom.ker_transferSylow_isComplement' T hcent).index_eq_card.symm.trans hi
    exact lift_normal_prime_sylow K (by rw [hK]; decide +kernel)
      (order1232_has_normal_eleven (FiniteGrp.of K) hK)

end Erdos1160
