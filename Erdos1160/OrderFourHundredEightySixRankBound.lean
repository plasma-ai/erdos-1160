module

public import Erdos1160.OrderFourHundredEightySix
import Erdos1160.FrattiniCoprimeSylow
import all Erdos1160.OrderOneHundredEightNormalBound
import Erdos1160.OrderTwoHundredFortyThree
import Erdos1160.TernarySylowTwoInvolutions
import Erdos1160.TwiceOddOrderCount

/-!
# The exceptional elementary abelian kernel at order 486
-/

@[expose] public section

namespace Erdos1160

private abbrev FiveTernary := FiniteGrp.of (Multiplicative (Fin 5 → ZMod 3))

private theorem fiveTernary_card : Nat.card FiveTernary = 243 := by
  change Nat.card (Fin 5 → ZMod 3) = 243
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  rfl

/-- The bound of 104 square-one automorphisms is needed for only one
kernel class. All other kernels have Frattini dimension at most four. -/
theorem g_four_hundred_eighty_six_le_of_exceptional_rank : g 486 ≤ 836992 := by
  have hcount := g_two_mul_odd_le_of_sylow_with_exception (k := 243) (B := 52) (E := 52)
    (by decide) FiveTernary fiveTernary_card (by
      intro K hK
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let S : Sylow 2 (MulAut K) := default
      have hgroup : IsPGroup 3 K := IsPGroup.of_card (n := 5) hK
      obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hgroup
      have hc : Nat.card (K ⧸ frattini K) = 3 ^ d := by
        rw [Nat.card_congr e.toEquiv]
        change Nat.card (Fin d → ZMod 3) = _
        rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      have hdiv := (frattini K).card_quotient_dvd_card
      rw [hc, hK] at hdiv
      have hd : d ≤ 5 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdiv
      obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding (by decide : 3 ≠ 2) hgroup S e
      have hle := card_square_one_le_of_injective f hf
      refine ⟨S, hle.trans (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_five hd T), ?_⟩
      intro hne
      have hnot : d ≠ 5 := by
        rintro rfl
        let q := QuotientGroup.mk' (frattini K)
        have hq : Function.Bijective q := (Nat.bijective_iff_surjective_and_card q).mpr
          ⟨QuotientGroup.mk'_surjective _, hK.trans hc.symm⟩
        exact hne ⟨(MulEquiv.ofBijective q hq).trans e⟩
      exact hle.trans (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four (by omega) T))
  exact hcount.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ g_order243_le) _)

end Erdos1160

/--
info: 'Erdos1160.g_four_hundred_eighty_six_le_of_exceptional_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_eighty_six_le_of_exceptional_rank
