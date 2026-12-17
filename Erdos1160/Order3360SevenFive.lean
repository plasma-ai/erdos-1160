module

public import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order2464And3432Solvable
import Erdos1160.Order1680PrimaryCount

/-! # Sylow normalizers and the degree-21 action at order 3360 -/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

theorem order3360_normalizer_mul_count {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hG : Nat.card G = 3360) :
    Nat.card (normalizer (P : Set G)) * Nat.card (Sylow p G) = 3360 := by
  rw [P.card_eq_index_normalizer, Subgroup.card_mul_index, hG]

variable [IsSimpleGroup G]

theorem order3360_seven_centralizer [Fact (Nat.Prime 7)] (hG : Nat.card G = 3360)
    (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G) :
    Nat.card (centralizer (P : Set G)) = 14 := by
  have hp := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 480) hG (by decide)).1
  obtain ⟨hm, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hp
  have h := order3360_normalizer_mul_count P hG
  rw [h7] at h
  rw [show Nat.card (normalizer (P : Set G)) = 28 by omega] at hm
  let a := Nat.card (P : Subgroup G).normalizerMonoidHom.range
  have ha : a ∣ 28 := hm ▸ dvd_mul_left _ _
  have hb : a ∣ 2 := Nat.dvd_gcd hd ha
  have ha₂ : a = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hb; change 1 < a at hgt; omega
  change Nat.card (centralizer (P : Set G)) * a = 28 at hm
  rw [ha₂] at hm
  omega

private theorem order3360_no_seven_in_five_normalizer [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 3360) (hns : ¬ Group.IsSolvable G)
    (h7 : Nat.card (Sylow 7 G) = 120) (Q : Sylow 5 G) :
    ¬ 7 ∣ Nat.card (normalizer (Q : Set G)) := by
  let N := normalizer (Q : Set G)
  let f := (Q : Subgroup G).normalizerMonoidHom
  have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 672) hG (by decide)).1
  obtain ⟨hm, hd, _⟩ := order1680_prime_sylow_centralizer_arithmetic hns Q hQ
  intro h
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 7 h
  have hfx : f x = 1 := by
    have h₁ : orderOf (f x) ∣ 7 := hx ▸ orderOf_map_dvd f x
    have h₂ : orderOf (f x) ∣ 4 := by
      exact (f.range.orderOf_dvd_natCard (show f x ∈ f.range from ⟨x, rfl⟩)).trans hd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h₁ h₂))
  have hk : x ∈ f.ker := MonoidHom.mem_ker.mpr hfx
  rw [show f.ker = _ from Subgroup.normalizerMonoidHom_ker (Q : Subgroup G)] at hk
  let D := zpowers (x : G)
  have hD : Nat.card D = 7 := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
  let P : Sylow 7 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
  have hQC : (Q : Subgroup G) ≤ centralizer (P : Set G) := by
    apply Subgroup.le_centralizer_iff.mp
    exact zpowers_le.mpr (show (x : G) ∈ centralizer (Q : Set G) from hk)
  have h5 := Subgroup.card_dvd_of_le hQC
  change Nat.card Q ∣ Nat.card (centralizer (P : Set G)) at h5
  rw [hQ, order3360_seven_centralizer hG hns h7 P] at h5
  norm_num at h5

private theorem order3360_no_twenty_one [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 3360) (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120)
    (h5 : Nat.card (Sylow 5 G) = 21) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 7 G := default
  let C := centralizer (P : Set G)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := C) 2
    (by rw [show Nat.card C = 14 from order3360_seven_centralizer hG hns h7 P]; decide)
  let t : G := z
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe z).trans hz
  have ht₁ : t ≠ 1 := by intro hh; rw [hh, orderOf_one] at ht; omega
  let X := Sylow 5 G
  let F := fixedBy X t
  have hcomm (g : P) (Q : X) : t • (g • Q) = g • (t • Q) := by
    change t • ((g : G) • Q) = (g : G) • (t • Q)
    rw [← mul_smul, ← mul_smul, Subgroup.mem_centralizer_iff.mp z.property (g : G) g.property]
  let : MulAction P F :=
    { smul := fun g x => ⟨g • (x : X), by
        change t • (g • (x : X)) = g • (x : X)
        rw [hcomm, show t • (x : X) = x.val from x.property]⟩
      one_smul := fun x => Subtype.ext (one_smul P (x : X))
      mul_smul := fun g h x => Subtype.ext (mul_smul g h (x : X)) }
  have he : IsEmpty (fixedPoints P F) := ⟨fun y => by
    let Q : Sylow 5 G := y.val.val
    have hp : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
      intro x hx
      have hfix := (mem_fixedPoints.mp y.property) (⟨x, hx⟩ : P)
      exact Sylow.smul_eq_iff_mem_normalizer.mp (congrArg (fun u : F => (u : X)) hfix)
    have hP : Nat.card P = 7 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 480) hG (by decide)).1
    exact order3360_no_seven_in_five_normalizer hG hns h7 Q (hP ▸ Subgroup.card_dvd_of_le hp)⟩
  let : IsEmpty (fixedPoints P F) := he
  have hm7 := P.isPGroup'.card_modEq_card_fixedPoints F
  rw [Nat.card_of_isEmpty (α := fixedPoints P F)] at hm7
  have hm4 := simple_involution_card_fixedBy_modEq_four (X := X)
    (by rw [hG]; decide : 2 < Nat.card G) (ht ▸ pow_orderOf_eq_one t)
  have hlt := order1040_simple_fixedBy_sylow_lt ht₁ (by rw [h5]; decide : 1 < Nat.card (Sylow 5 G))
  change Nat.card F % 4 = Nat.card (Sylow 5 G) % 4 at hm4
  change Nat.card F < Nat.card (Sylow 5 G) at hlt
  change Nat.card F % 7 = 0 % 7 at hm7
  rw [h5] at hlt hm4
  omega

theorem order3360_simple_five_cases [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 3360) (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120) :
    Nat.card (Sylow 5 G) = 56 ∨ Nat.card (Sylow 5 G) = 336 := by
  let P : Sylow 5 G := default
  have hp := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 672) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 672 := hp.2 ▸ P.card_dvd_index
  have h := order3360_normalizer_mul_count P hG
  have hn : Nat.card (normalizer (P : Set G)) = 3360 / Nat.card (Sylow 5 G) := by
    rw [← h, Nat.mul_div_cancel _ Nat.card_pos]
  have hne := order3360_no_seven_in_five_normalizer hG hns h7 P
  rw [hn] at hne
  have hc := card_sylow_modEq_one 5 G
  have htest : ∀ d ∈ (672 : ℕ).divisors, d ≡ 1 [MOD 5] → ¬ 7 ∣ 3360 / d →
      d = 21 ∨ d = 56 ∨ d = 336 := by decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hc hne with hm | hm
  · exact (order3360_no_twenty_one hG hns h7 hm).elim
  · exact hm

end Erdos1160
