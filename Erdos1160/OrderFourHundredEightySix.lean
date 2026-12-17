module

public import Erdos1160.Classes
import Erdos1160.FrattiniCoprimeSylow
import all Erdos1160.OrderOneHundredEightNormalBound
import Erdos1160.OrderTwoHundredFortyThree
import Erdos1160.TernarySylowTwoInvolutions
import Erdos1160.TwiceOddOrderCount

/-!
# Groups of order four hundred eighty-six

A complement of order two acts on a normal kernel of order 243. An
involution in the kernel automorphism group is conjugate into a fixed
Sylow two subgroup, which embeds into a ternary linear group of
dimension at most five.
-/

@[expose] public section

namespace Erdos1160

private theorem card_involutions_order_two_hundred_forty_three_sylow_two_le
    {P : Type*} [Group P] [Finite P] [Fact (Nat.Prime 2)]
    (hP : Nat.card P = 243) (S : Sylow 2 (MulAut P)) :
    Nat.card {s : S // s ^ 2 = 1} ≤ 104 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hgroup : IsPGroup 3 P := IsPGroup.of_card (n := 5) hP
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hgroup
  have hdiv := prime_frattini_dimension_dvd_card e
  rw [hP] at hdiv
  have hd : d ≤ 5 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdiv
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding (by decide : 3 ≠ 2) hgroup S e
  exact (card_square_one_le_of_injective f hf).trans
    (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_five hd T)

/-- There are at most 1673880 isomorphism classes of groups of order 486. -/
theorem g_four_hundred_eighty_six_le : g 486 ≤ 1673880 := by
  let K₀ := FiniteGrp.of (Multiplicative (ZMod 243))
  have hK₀ : Nat.card K₀ = 243 := by
    change Nat.card (Multiplicative (ZMod 243)) = 243
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcount := g_two_mul_odd_le_of_sylow_with_exception (k := 243) (B := 104) (E := 0)
    (by decide) K₀ hK₀ (by
      intro K hK
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := default
      have h := card_involutions_order_two_hundred_forty_three_sylow_two_le hK S
      exact ⟨S, h, fun _ => h⟩)
  exact hcount.trans (by simpa using Nat.mul_le_mul_left 104 g_order243_le)

/--
info: 'Erdos1160.g_four_hundred_eighty_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_eighty_six_le

end Erdos1160
