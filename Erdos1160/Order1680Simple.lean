module

public import Erdos1160.Order1680PrimaryCount
public import Erdos1160.Order1680SimpleInvolutions

import all Erdos1160.Order1040InvolutionIncidence

/-!
# The simple case at order 1680

The only surviving Sylow five counts give contradictions, using either
the disjoint primary element counts or a Sylow three normalizer.
-/

@[expose] public section

open Subgroup
open scoped Pointwise

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem order1680_sylow_centralizer_card_eq {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) : Nat.card (centralizer (P : Set G)) = Nat.card (centralizer (Q : Set G)) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  let e := MulAut.conj g
  have he (x : G) : x ∈ centralizer (P : Set G) ↔ e x ∈ centralizer (Q : Set G) := by
    simpa only [e, hg] using order1040_centralizer_move g x P
  exact Nat.card_congr (e.toEquiv.subtypeEquiv he)

variable [IsSimpleGroup G]

/-- Order 1680 with 120 Sylow seven subgroups is incompatible with simplicity. -/
theorem false_of_order1680_simple_of_sylow_seven_count (hG : Nat.card G = 1680)
    (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120) : False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases order1680_simple_sylow_five_cases hG hns with h5 | h5
  · let P : Sylow 3 G := default
    let Q : Sylow 5 G := default
    have hp : Nat.card P = 3 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 560) hG (by decide)).1
    have hq : Nat.card Q = 5 :=
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 336) hG (by decide)).1
    obtain ⟨hpProd, hpDiv, hpLt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hp
    have hpAct := ((Nat.dvd_prime Nat.prime_two).mp hpDiv).resolve_left (by omega : _ ≠ 1)
    rw [hpAct] at hpProd
    let : IsCyclic P := isCyclic_of_prime_card hp
    let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
    have hpLe : (P : Subgroup G) ≤ centralizer (P : Set G) := Subgroup.le_centralizer (H := (P : Subgroup G))
    have hpDvd := Subgroup.card_dvd_of_le hpLe
    change Nat.card P ∣ Nat.card (centralizer (P : Set G)) at hpDvd
    rw [hp] at hpDvd
    obtain ⟨c3, hc3⟩ := hpDvd
    have hP := order1680_sylow_normalizer_card_mul_count P hG
    rw [← hpProd, hc3] at hP
    have h3 : Nat.card (Sylow 3 G) * c3 = 280 := by
      rw [show 3 * c3 * 2 * Nat.card (Sylow 3 G) = 6 * (Nat.card (Sylow 3 G) * c3) by ring] at hP
      omega
    obtain ⟨hqProd, hqDiv, hqLt⟩ := order1680_prime_sylow_centralizer_arithmetic hns Q hq
    have hQ := order1680_sylow_normalizer_card_mul_count Q hG
    rw [h5] at hQ
    have hQ80 : Nat.card (normalizer (Q : Set G)) = 80 := by omega
    rw [hQ80] at hqProd
    have hcases : ∀ d ∈ (4 : ℕ).divisors, 1 < d → d = 2 ∨ d = 4 := by decide +kernel
    rcases hcases _ (Nat.mem_divisors.mpr ⟨hqDiv, by decide⟩) hqLt with hqAct | hqAct
    · rw [hqAct] at hqProd
      have hc5 : Nat.card (centralizer (Q : Set G)) = 5 * 8 := by omega
      exact false_of_order1680_sylow_five_twenty_one_primary hG h3 h5 h7
        (fun R => (order1680_sylow_centralizer_card_eq R P).trans hc3) (Or.inr rfl)
        (fun R => (order1680_sylow_centralizer_card_eq R Q).trans hc5)
        (fun R => (order1680_sylow_seven_centralizer hG hns h7 R).2)
        (order1680_involutions_lower_bound hG hns h7)
    · rw [hqAct] at hqProd
      have hc5 : Nat.card (centralizer (Q : Set G)) = 5 * 4 := by omega
      exact false_of_order1680_sylow_five_twenty_one_primary hG h3 h5 h7
        (fun R => (order1680_sylow_centralizer_card_eq R P).trans hc3) (Or.inl rfl)
        (fun R => (order1680_sylow_centralizer_card_eq R Q).trans hc5)
        (fun R => (order1680_sylow_seven_centralizer hG hns h7 R).2)
        (order1680_involutions_lower_bound hG hns h7)
  · exact false_of_order1680_fifty_six_sylow_five hG hns h7 h5

end Erdos1160

/--
info: 'Erdos1160.false_of_order1680_simple_of_sylow_seven_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_order1680_simple_of_sylow_seven_count
