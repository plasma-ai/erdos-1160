module

public import Erdos1160.CentralizingSylowFixedCountScreen
public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.Order1680SimpleNormalizers

@[expose] public section

open Subgroup Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem false_of_order9240_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 9240) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h5 (Q : Sylow 5 G) := actual_incidence_conditions 3 (by decide : 2 < 9240) hG
    (by decide : 9240 = 5 * 1848) (by decide) hns Q
  have h11 (P : Sylow 11 G) := actual_incidence_conditions 3 (by decide : 2 < 9240) hG
    (by decide : 9240 = 11 * 840) (by decide) hns P
  let P : Sylow 11 G := default
  obtain ⟨hP,hN,hdiv,hcond⟩ := h11 P
  have hlink := linkedSylowIncidence_of_actual (fun Q => (h5 Q).1) (fun Q => (h5 Q).2.1) P hP hN
  have ht : ∀ r ∈ (1848 : ℕ).divisors, primeSylowIncidenceConditions 3 9240 5 r →
      ∀ s ∈ (840 : ℕ).divisors, primeSylowIncidenceConditions 3 9240 11 s →
        linkedSylowIncidence 9240 5 11 r s → s = 210 := by decide +kernel
  have hs := ht _ (h5 default).2.2.1 (h5 default).2.2.2 _ hdiv hcond hlink
  rw [hs] at hN
  change Nat.card (normalizer (P : Set G)) = 44 at hN
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hm,hd,hpos⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = _ at hm
  rw [hN] at hm
  have h44 : Nat.card f.range ∣ 44 := hm ▸ dvd_mul_left _ _
  have h2 : Nat.card f.range ∣ 2 := Nat.dvd_gcd h44 hd
  have hv : Nat.card f.range = 2 := by
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    change 1 < Nat.card f.range at hpos
    omega
  rw [hv] at hm
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 2
    (show 2 ∣ Nat.card (centralizer (P : Set G)) by omega)
  exact false_of_centralizing_sylow_fixed_count (by decide) (by decide : 2 < 9240) hG
    (fun S => (h11 S).1) hs (by decide) P z ((Subgroup.orderOf_coe z).trans hz) z.property (by decide +kernel)

end Erdos1160.SeedFourteen
