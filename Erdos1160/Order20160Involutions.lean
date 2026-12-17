module

public import Erdos1160.Order20160Remaining
public import Erdos1160.PairedInvolutionCentralizers

import Erdos1160.SeedThirteenPrimeSocleDivisors

/-!
# Inverse fusion at five

The normalizer of order ten forces each involution class to contain
an inverter of a given element of order five. The inverters form a
single conjugacy class under the Sylow five-subgroup.
-/

@[expose] public section

open Subgroup Erdos1160.CharacterRows Erdos1160.SeedThirteen

namespace Erdos1160.Order20160

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem involution_class (hG : Nat.card G = 20160) (hr : Nat.card (Sylow 5 G) = 2016) :
    ∃ z : G, orderOf z = 2 ∧ Nat.card (centralizer ({z} : Set G)) = 64 ∧
      ∀ t : G, orderOf t = 2 → IsConj z t := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hns := not_solvable hG
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  have hN : Nat.card (normalizer (P : Set G)) = 2 * 5 := by
    have he := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hr, hG] at he
    omega
  have ht : ∀ c ∈ socleFactoredDivisors 20160, 64 ∣ c → c ^ 2 ≤ 20160 → c = 64 := by
    decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  exact paired_involution_centralizers (by decide : 2 < 5) hG hns P hP hN
    (fun T => (sylow_card_index_of_card_eq_prime_pow_mul T (a := 6) (k := 315) hG (by decide)).1)
    (fun c hc => ht c (Nat.mem_divisors.mpr ⟨hc, by decide⟩))

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.involution_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.involution_class
