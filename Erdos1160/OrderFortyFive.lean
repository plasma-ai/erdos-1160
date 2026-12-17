module

public import Erdos1160.OrderSixtyNormalFive
public import Erdos1160.PrimeCofactor
import Erdos1160.PrimeSquareAndFifteen

/-!
# Groups of order forty-five

The Sylow five subgroup is normal, and the complement of order nine has
trivial action because the kernel automorphism group has order four.
-/

@[expose] public section

namespace Erdos1160

/-- At most two classes have order forty-five. -/
theorem g_forty_five_le_two : g 45 ≤ 2 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 45} =
      {G : FiniteGrp.{0} | Nat.card G = 45 ∧ HasNormalPrime 5 G} := by
    ext G
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    apply exists_normal_prime_of_unique_sylow_count Nat.prime_five (by decide : Nat.Coprime 5 9) _ h
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
    change d % 5 = 1 at hm
    have hne : d ≠ 6 := fun h => (by decide : ¬ 6 ∣ 9) (h ▸ hd)
    omega
  have hbound : gWith (HasNormalPrime 5) 45 ≤ 1 * g 9 := by
    apply normal_prime_classes_le_of_actions_le 5 9 1 (by decide)
    intro P hP
    have hc : (Nat.card (⊤ : Subgroup P)).Coprime (5 - 1) := by
      rw [Subgroup.card_top, hP]
      decide
    simpa only [Subgroup.index_top] using
      card_actions_on_prime_le_index_of_coprime 5 (⊤ : Subgroup P) hc
  calc
    g 45 = gWith (HasNormalPrime 5) 45 := by
      unfold g gWith
      rw [horders]
    _ ≤ 1 * g 9 := hbound
    _ = 2 := by rw [g_nine, one_mul]

end Erdos1160

/-- info: 'Erdos1160.g_forty_five_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_forty_five_le_two
