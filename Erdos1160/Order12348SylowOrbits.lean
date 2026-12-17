module

public import Erdos1160.SeedFourteenCrossSylowRows
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.Order1980Simple
import all Erdos1160.Order3960RadicalQuotients

public section

open Subgroup MulAction Finset

open scoped IsMulCommutative

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A Sylow seven subgroup acting on the 36 Sylow sevens has orbits of size one
or seven. On each orbit its image has order dividing seven. -/
theorem nonsolvable_zero_12348 : gWith (fun G => ¬ Group.IsSolvable G) 12348 = 0 := by
  apply zero_of_additional_exclusions (by decide) {12348} (by decide +kernel)
  intro G _ hs h
  have hg := mem_singleton.mp h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 36) hg (by decide)
  obtain ⟨hd, hgt, hm, _⟩ := cross_sylow_count P (by rw [hg]; decide) hs hi
  have test : ∀ r ∈ (36 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 7] → r = 36 := by decide
  have hr := test _ hd hgt hm
  let X := Sylow 7 G
  let f := toPermHom G X
  have hf : Function.Injective f := injective_sylow_action_of_simple hgt
  have hN : normalizer (P : Set G) = P.toSubgroup := by
    apply (eq_of_le_of_card_ge Subgroup.le_normalizer ?_).symm
    have hh := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hr, hg] at hh
    have hc : Nat.card (normalizer (P : Set G)) = 343 :=
      Nat.eq_of_mul_eq_mul_right (by decide : 0 < 36) hh
    exact hc.trans_le hP.ge
  have comm (a b : P) : a * b = b * a := by
    apply Subtype.ext
    apply hf
    ext1 x
    let O := orbit P x
    let v := toPermHom P O
    have ho : Nat.card O ≤ 36 := (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hr.le
    obtain ⟨i, hpow⟩ := P.isPGroup'.card_orbit x
    have hsmall : Nat.card O ≤ 7 := by
      by_contra! h
      have hi' : 2 ≤ i := by
        by_contra! hl
        interval_cases i <;> simp_all [O]
      have hh : 7 ^ 2 ≤ 7 ^ i := Nat.pow_le_pow_right (by decide) hi'
      change Nat.card O = 7 ^ i at hpow
      omega
    have hdP : Nat.card v.range ∣ Nat.card P := Subgroup.card_dvd_of_surjective v.rangeRestrict_surjective
    rw [hP] at hdP
    have hdS : Nat.card v.range ∣ (7 : ℕ).factorial := by
      have hh := v.range.card_subgroup_dvd_card
      rw [Nat.card_perm] at hh
      exact hh.trans (Nat.factorial_dvd_factorial hsmall)
    let : IsCyclic v.range := isCyclic_of_card_dvd_prime (p := 7) (Nat.dvd_gcd hdP hdS)
    have hcomm : v a * v b = v b * v a := congrArg Subtype.val (mul_comm (v.rangeRestrict a) (v.rangeRestrict b))
    let x' : O := ⟨x, mem_orbit_self x⟩
    have hxy := congrArg (fun t : Equiv.Perm O => ((t x' : O) : X)) hcomm
    change (((a : G) * (b : G)) • x) = (((b : G) * (a : G)) • x)
    change ((a • (b • x') : O) : X) = ((b • (a • x') : O) : X) at hxy
    rw [mul_smul, mul_smul]
    have hv (c : P) (y : orbit P x) : ((c • y : orbit P x) : X) = (c : G) • (y : X) := by
      exact (MulAction.orbit.coe_smul (m := c) (a' := y)).trans (by rfl)
    calc
      (a : G) • (b : G) • x = (a : G) • ((b • x' : O) : X) := congrArg _ (hv b x').symm
      _ = ((a • b • x' : O) : X) := (hv a _).symm
      _ = ((b • a • x' : O) : X) := hxy
      _ = (b : G) • ((a • x' : O) : X) := hv b _
      _ = (b : G) • (a : G) • x := congrArg _ (hv a x')
  let : IsMulCommutative P := isMulCommutative_iff.mpr comm
  exact noncentral_sylow_normalizer_of_simple P (by omega) (by omega)
    (hN ▸ Subgroup.le_centralizer (H := P.toSubgroup))

end Erdos1160.SeedFourteen
