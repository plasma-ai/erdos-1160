module

public import Erdos1160.ForcedInverter
public import Erdos1160.PairedInvolutionCentralizers

/-!
# Involutions at order 29120

The paired character equation at seven forces every involution class
to contain an inverter. These inverters form a single orbit under the
Sylow seven-subgroup. The class square bound then determines the size
of the centralizer of a central involution in a Sylow two-subgroup.
-/

@[expose] public section

open Subgroup Erdos1160.CharacterRows Erdos1160.SeedThirteen

namespace Erdos1160.Order29120

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem seven_29120 : ForcedInverter 29120 7 4160 2 64 65 := by decide +kernel
theorem thirteen_29120 : ForcedInverter 29120 13 2240 4 0 0 := by decide +kernel

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

omit [IsSimpleGroup G] in
theorem two_card (hG : Nat.card G = 29120) (T : Sylow 2 G) : Nat.card T = 64 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (sylow_card_index_of_card_eq_prime_pow_mul T (a := 6) (k := 455) hG (by decide)).1

theorem involution_class (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) :
    ∃ z : G, orderOf z = 2 ∧ Nat.card (centralizer ({z} : Set G)) = 64 ∧
      ∀ t : G, orderOf t = 2 → IsConj z t := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := default
  obtain ⟨hP, _, hN⟩ := seven_29120.normalizer (by decide) (by decide) rfl (by decide) hG hns P
  have ht : ∀ c ∈ socleFactoredDivisors 29120, 64 ∣ c → c ^ 2 ≤ 29120 → c = 64 := by
    decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  exact paired_involution_centralizers (by decide : 2 < 7) hG hns P hP hN
    (two_card hG)
    (fun c hc => ht c (Nat.mem_divisors.mpr ⟨hc, by decide⟩))

end Erdos1160.Order29120
