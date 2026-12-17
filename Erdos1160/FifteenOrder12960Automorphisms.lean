module

public import Erdos1160.Order12960LargeFiveAutomorphisms
public import Erdos1160.Order12960SmallerFiveAutomorphisms
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # An automorphism bound at order 12960 -/

@[expose] public section

namespace Erdos1160.SeedFifteen

theorem card_mulAut_order12960_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 12960)
    (hns : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 4353564672000 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  obtain ⟨_, _, hr, hcond⟩ := actual_incidence_conditions 0 (by decide : 2 < 12960) hG
    (by decide : 12960 = 5 * 2592) (by decide) hns P
  have table : ∀ d ∈ SeedThirteen.socleFactoredDivisors 2592, d ≡ 1 [MOD 5] →
      ¬ (12960 / d).Coprime 4 → d ≤ 216 ∨ d = 1296 := by decide +kernel
  rw [SeedThirteen.socleFactoredDivisors_eq] at table
  rcases table _ hr hcond.2.1 hcond.2.2.2.1 with small | large
  · exact (aut_12960_le_of_small_five G hG small).trans (by decide)
  · exact card_mulAut_simple_12960_le_of_1296_sylow_five G hG hns large

end Erdos1160.SeedFifteen
