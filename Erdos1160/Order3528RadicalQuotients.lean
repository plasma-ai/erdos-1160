module

public import Erdos1160.Order3528SimpleDivisors
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.RadicalFreeProductSocleProfile
import Erdos1160.OrderOneHundredSixtyEightSylow
import Erdos1160.OrderFiveHundredFourSimpleTwo
import all Erdos1160.Order3300RadicalQuotients
import all Erdos1160.Order3960RadicalQuotients

/-!
# Solvable radical quotients at order 3528
-/

@[expose] public section

open Finset MulAction

namespace Erdos1160

private theorem order3528_radical_free_card (G : FiniteGrp.{0}) (hd : Nat.card G ∣ 3528)
    (hpos : 1 < Nat.card G) (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    Nat.card G = 168 ∨ Nat.card G = 504 := by
  classical
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hrad
  have horder (i : Fin k) : Nat.card (F i) = 168 ∨ Nat.card (F i) = 504 := by
    obtain ⟨hc, hi, hnc⟩ := hF i
    let : IsSimpleGroup (F i) := hi
    have hns : ¬ Group.IsSolvable (F i) := fun h => hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    exact card_cases_of_simple_dvd_3528 (F i) hns (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hd))
  have hm (i : Fin k) : 168 ∣ s i := by
    rw [← (hF i).1]
    rcases horder i with h | h <;> rw [h]; decide
  have hp : 168 ^ k ∣ Nat.card G := by
    have h := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin k => 168) s (fun i _ => hm i)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h.trans hprod
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
    by_contra h
    have hh := (pow_dvd_pow 168 (show 2 ≤ k by omega)).trans (hp.trans hd)
    exact (by decide : ¬ 168 ^ 2 ∣ 3528) hh
  subst k
  have eS : socle G ≃* F 0 := e.trans (MulEquiv.piUnique _)
  let f := (MulAut.congr eS).toMonoidHom.comp (MulAut.conjNormal (H := socle G))
  have hf := (MulAut.congr eS).injective.comp (socle_conjugation_injective_of_radical_free hrad)
  let : IsSimpleGroup (F 0) := (hF 0).2.1
  have bound {p : ℕ} [Fact p.Prime] (hc : 1 < Nat.card (Sylow p (F 0)))
      (hsmall : Nat.card (Sylow p (F 0)) ≤ 9) : Nat.card G ∣ Nat.factorial 9 := by
    let X := Sylow p (F 0)
    let ψ := MulAction.toPermHom (MulAut (F 0)) X
    have hρ := injective_sylow_action_of_simple hc
    have hh := Subgroup.card_dvd_of_injective (ψ.comp f) ((mulAut_sylow_action_injective hρ).comp hf)
    rw [Nat.card_perm] at hh
    exact hh.trans (Nat.factorial_dvd_factorial hsmall)
  have hfac : Nat.card G ∣ Nat.factorial 9 := by
    rcases horder 0 with h168 | h504
    · let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
      let P : Sylow 7 (F 0) := default
      obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 24) h168 (by decide)
      have hc : Nat.card (Sylow 7 (F 0)) = 8 := by
        refine (card_sylow_seven_eq_one_or_eight P (dvd_of_eq hi)).resolve_left ?_
        intro h1
        let : Subsingleton (Sylow 7 (F 0)) := Finite.card_le_one_iff_subsingleton.mp h1.le
        let : P.toSubgroup.Normal := P.normal_of_subsingleton
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
        · rw [h, Subgroup.card_bot] at hP
          contradiction
        · rw [h, Subgroup.card_top, h168] at hP
          contradiction
      exact bound (p := 7) (by rw [hc]; decide) (by rw [hc]; decide)
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hc := order_five_hundred_four_simple_card_sylow_two h504
      exact bound (p := 2) (by rw [hc]; decide) (by rw [hc])
  have hd504 : Nat.card G ∣ 504 := Nat.dvd_gcd hd hfac
  have test : ∀ d ∈ (504 : ℕ).divisors, 168 ∣ d → d = 168 ∨ d = 504 := by decide +kernel
  exact test _ (Nat.mem_divisors.mpr ⟨hd504, by decide⟩) (by simpa only [pow_one] using hp)

/-- The quotient by the solvable radical of a nonsolvable order-3528 group has order 168 or 504. -/
theorem order3528_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 3528)
    (hns : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 168 G ∨ HasSolvableRadicalQuotientOrder 504 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 3528 := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  exact order3528_radical_free_card Q hd hpos (quotient_solvableRadical_no_solvable_normal_subgroup G)

end Erdos1160
