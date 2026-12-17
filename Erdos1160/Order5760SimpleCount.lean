module

public import Erdos1160.Order5760NinetySixSimpleCount
public import Erdos1160.Order5760PairedFiveObstruction
public import Erdos1160.ThirtySixFiveLargeTwo
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order5760_simple_le :
    gWith (fun G => IsSimpleGroup G) 5760 ≤ 5648944627190568517632000 := by
  apply le_trans _ gWith_order5760_simple_ninety_six_fives_le
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hp : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 5760)
    omega
  let P : Sylow 5 G := default
  have h := actual_incidence_conditions 3 (by decide : 2 < 5760) hG
    (by decide : 5760 = 5 * 1152) (by decide) hns P
  have ht : ∀ r ∈ (1152 : ℕ).divisors, primeSylowIncidenceConditions 3 5760 5 r →
      r = 36 ∨ r = 96 ∨ r = 576 := by decide +kernel
  refine ⟨G, ⟨hG, hs, ?_⟩, rfl⟩
  rcases ht _ h.2.2.1 h.2.2.2 with hn | hn | hn
  · exact (false_of_simple_order5760_thirty_six_fives hG hn).elim
  · exact hn
  · exact (false_of_simple_order5760_five_hundred_seventy_six_fives hG hn).elim

end Erdos1160
