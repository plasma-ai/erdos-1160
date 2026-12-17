module

public import Erdos1160.Definitions
import Erdos1160.PrimeCubeCount
import Erdos1160.QuinaryFrattini
import Erdos1160.TwiceOddOrderCount

/-!
# An upper bound for groups of order two hundred fifty
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- At most 16,640 isomorphism classes of groups have order 250. -/
theorem g_two_hundred_fifty_le : g 250 ≤ 16640 := by
  let K₀ := FiniteGrp.of (Multiplicative (ZMod 125))
  have hK₀ : Nat.card K₀ = 125 := by
    change Nat.card (Multiplicative (ZMod 125)) = 125
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h := g_two_mul_odd_le_of_sylow_with_exception (k := 125) (B := 128) (E := 0)
    (by decide) K₀ hK₀ (fun K hK => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := Classical.choice inferInstance
      have hS : Nat.card {a : S // a ^ 2 = 1} ≤ 128 :=
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
          (card_sylow_two_mulAut_order_one_hundred_twenty_five_le hK S)
      exact ⟨S, hS, fun _ => hS⟩)
  exact h.trans (by simpa using Nat.mul_le_mul_left 128 g_one_hundred_twenty_five_le)

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_fifty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_fifty_le
