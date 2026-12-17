module

public import Erdos1160.Classes
import Erdos1160.CharacteristicAutomorphismKernel
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.OrderThreeHundredFiftyOne
import Erdos1160.TwiceOddOrderCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Groups of order 702

The odd kernel has a characteristic Sylow subgroup of order thirteen
or twenty-seven. The two corresponding factors bound its automorphisms.
-/

@[expose] public section

namespace Erdos1160

private theorem card_sylow_two_mulAut_order_thirteen_le {K : Type*} [Group K] [Finite K]
    [Fact (Nat.Prime 2)] (hK : Nat.card K = 13) (S : Sylow 2 (MulAut K)) : Nat.card S ≤ 4 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply card_sylow_mulAut_le_of_prime_power (p := 13) (a := 1) (by decide) hK S
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod 13), ZMod.card]
  interval_cases d <;> decide +kernel

private theorem card_sylow_two_mulAut_order_twenty_seven_le {K : Type*} [Group K] [Finite K]
    [Fact (Nat.Prime 2)] (hK : Nat.card K = 27) (S : Sylow 2 (MulAut K)) : Nat.card S ≤ 32 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply card_sylow_mulAut_le_of_prime_power (p := 3) (a := 3) (by decide) hK S
  intro d hd
  rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
  interval_cases d <;> decide +kernel

private theorem card_sylow_two_mulAut_order351_le {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 351) (S : Sylow 2 (MulAut K)) : Nat.card S ≤ 128 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbound (N : Subgroup K) [N.Characteristic] (hodd : Odd (Nat.card N)) {a b : ℕ}
      (hA : ∀ A : Sylow 2 (MulAut N), Nat.card A ≤ a)
      (hB : ∀ B : Sylow 2 (MulAut (K ⧸ N)), Nat.card B ≤ b) :
      Nat.card S ≤ a * b := by
    let : Finite (MulAut N) :=
      Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let : Finite (MulAut (K ⧸ N)) := Finite.of_injective
      (fun e : MulAut (K ⧸ N) => (e : K ⧸ N → K ⧸ N)) DFunLike.coe_injective
    obtain ⟨A, B, f, hf⟩ := exists_sylow_two_mulAut_embedding N hodd S
    calc
      _ ≤ Nat.card (A × B) := Nat.card_le_card_of_injective f hf
      _ = Nat.card A * Nat.card B := Nat.card_prod _ _
      _ ≤ _ := Nat.mul_le_mul (hA A) (hB B)
  rcases order_three_hundred_fifty_one_normal_or_split hK with ⟨N, hnormal, hN⟩ | ⟨N, hnormal, hN, _⟩
  · let : Fact (Nat.Prime 13) := ⟨by decide⟩
    let P : Sylow 13 K := Sylow.ofCard N (by rw [hN, hK]; decide +kernel)
    let : N.Characteristic := P.characteristic_of_normal hnormal
    have hQ : Nat.card (K ⧸ N) = 27 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hK, hN]
    exact hbound N (hN ▸ (by decide : Odd 13))
      (card_sylow_two_mulAut_order_thirteen_le hN)
      (card_sylow_two_mulAut_order_twenty_seven_le hQ)
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let P : Sylow 3 K := Sylow.ofCard N (by rw [hN, hK]; decide +kernel)
    let : N.Characteristic := P.characteristic_of_normal hnormal
    have hQ : Nat.card (K ⧸ N) = 13 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hK, hN]
    exact hbound N (hN ▸ (by decide : Odd 27))
      (card_sylow_two_mulAut_order_twenty_seven_le hN)
      (card_sylow_two_mulAut_order_thirteen_le hQ)

/-- At most 18,560 isomorphism classes have order 702. -/
theorem g_seven_hundred_two_le : g 702 ≤ 18560 := by
  let K₀ := FiniteGrp.of (Multiplicative (ZMod 351))
  have hK₀ : Nat.card K₀ = 351 := by
    change Nat.card (Multiplicative (ZMod 351)) = 351
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h := g_two_mul_odd_le_of_sylow_with_exception (k := 351) (B := 128) (E := 0)
    (by decide) K₀ hK₀ (fun K hK => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := default
      have hS : Nat.card {a : S // a ^ 2 = 1} ≤ 128 :=
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
          (card_sylow_two_mulAut_order351_le hK S)
      exact ⟨S, hS, fun _ => hS⟩)
  exact h.trans (by simpa only [Nat.add_zero] using Nat.mul_le_mul_left 128 g_three_hundred_fifty_one_le)

end Erdos1160

/-- info: 'Erdos1160.g_seven_hundred_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_two_le
