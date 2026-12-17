module

public import Erdos1160.OrderEightyOne
public import Erdos1160.OrderEightyOneAutomorphismOrder
public import Erdos1160.TwiceOddOrderCount

/-!
# Groups of order 162

A complement of order two acts on an order-eighty-one kernel. The
elementary abelian kernel has a larger automorphism budget than the
other kernel classes.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 15,264 isomorphism classes of groups of order 162. -/
theorem g_one_hundred_sixty_two_le : g 162 ≤ 15264 := by
  let K₀ := FiniteGrp.of ElementaryTernaryEightyOne
  have hK₀ : Nat.card K₀ = 81 := by
    change Nat.card (Fin 4 → ZMod 3) = 81
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide
  have hcount := g_two_mul_odd_le_of_sylow_with_exception (k := 81) (B := 32) (E := 480)
    (by decide) K₀ hK₀ (by
      intro K hK
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := default
      have h := order_eighty_one_aut_sylow_two_le hK S
      have hinv : Nat.card {a : S // a ^ 2 = 1} ≤ Nat.card S :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      exact ⟨S, hinv.trans h.1, fun he => hinv.trans (h.2 he)⟩)
  calc
    g 162 ≤ 32 * g 81 + 480 := hcount
    _ ≤ 32 * 462 + 480 := Nat.add_le_add_right (Nat.mul_le_mul_left 32 g_eighty_one_le) 480
    _ = 15264 := by decide +kernel

/--
info: 'Erdos1160.g_one_hundred_sixty_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_sixty_two_le

end Erdos1160
