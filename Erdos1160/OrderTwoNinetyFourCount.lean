module

public import Erdos1160.OrderOneFortySevenSharp
public import Erdos1160.CharacteristicAutomorphismKernel
import Erdos1160.SylowCore
import Erdos1160.TwiceOddOrderCount

/-!
# Groups of order 294

The odd kernel has a characteristic Sylow seven subgroup. This bounds its
Sylow two automorphisms using a kernel of order forty-nine and a quotient of
order three.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem sylow_seven_of_card_147 {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 147) (P : Sylow 7 K) :
    Nat.card P = 49 ∧ P.index = 3 ∧ Subsingleton (Sylow 7 K) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 3)
    hK (by decide)
  have hle : Nat.card (Sylow 7 K) ≤ 3 :=
    Nat.le_of_dvd (by decide) (hidx ▸ P.card_dvd_index)
  have hm := card_sylow_modEq_one (p := 7) (G := K)
  change Nat.card (Sylow 7 K) % 7 = 1 % 7 at hm
  exact ⟨hP, hidx, Finite.card_le_one_iff_subsingleton.mp (by omega)⟩

/-- A normal Sylow subgroup of order forty-nine and index three makes the kernel solvable. -/
theorem isSolvable_of_card_147 {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 147) : Group.IsSolvable K := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 7 K := default
  obtain ⟨_, hidx, hsub⟩ := sylow_seven_of_card_147 hK P
  let : Subsingleton (Sylow 7 K) := hsub
  let : (P : Subgroup K).Normal := P.normal_of_subsingleton
  exact isSolvable_of_normal_sylow_of_index_eq_prime_pow P (q := 3) (a := 1)
    (by simpa only [pow_one] using hidx)

/-- A Sylow two subgroup of the automorphism group of the order-147 kernel
embeds into groups of orders at most thirty-two and two. -/
theorem card_sylow_two_mulAut_order147_le {K : Type} [Group K] [Finite K]
    (hK : Nat.card K = 147) (S : Sylow 2 (MulAut K)) : Nat.card S ≤ 64 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 7 K := default
  obtain ⟨hP, hidx, hsub⟩ := sylow_seven_of_card_147 hK P
  let : Subsingleton (Sylow 7 K) := hsub
  let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
  have hodd : Odd (Nat.card P) := hP ▸ (by decide : Odd 49)
  obtain ⟨A, B, f, hf⟩ := exists_sylow_two_mulAut_embedding (P : Subgroup K) hodd S
  have hA : Nat.card A ≤ 32 := card_sylow_two_mulAut_forty_nine_le hP A
  have hQ : Nat.card (K ⧸ (P : Subgroup K)) = 3 := P.index_eq_card.symm.trans hidx
  let : IsCyclic (K ⧸ (P : Subgroup K)) := isCyclic_of_prime_card hQ
  have hAut : Nat.card (MulAut (K ⧸ (P : Subgroup K))) = 2 := by
    rw [IsCyclic.card_mulAut, hQ]
    decide
  let : Finite (MulAut (K ⧸ (P : Subgroup K))) := Finite.of_injective
    (fun e : MulAut (K ⧸ (P : Subgroup K)) => (e : (K ⧸ (P : Subgroup K)) → _))
    DFunLike.coe_injective
  have hB : Nat.card B ≤ 2 := (Nat.card_le_card_of_injective
    (Subtype.val : B → MulAut (K ⧸ (P : Subgroup K))) Subtype.val_injective).trans_eq hAut
  calc
    _ ≤ Nat.card (A × B) := Nat.card_le_card_of_injective f hf
    _ = Nat.card A * Nat.card B := Nat.card_prod _ _
    _ ≤ 32 * 2 := Nat.mul_le_mul hA hB
    _ = _ := rfl

/-- At most six hundred forty classes have order 294. -/
theorem g_two_hundred_ninety_four_le_640 : g 294 ≤ 640 := by
  let K₀ := FiniteGrp.of (Multiplicative (ZMod 147))
  have hK₀ : Nat.card K₀ = 147 := by
    change Nat.card (Multiplicative (ZMod 147)) = 147
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h := g_two_mul_odd_le_of_sylow_with_exception (k := 147) (B := 64) (E := 0)
    (by decide) K₀ hK₀ (fun K hK => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut K) := default
      have hS : Nat.card {a : S // a ^ 2 = 1} ≤ 64 :=
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
          (card_sylow_two_mulAut_order147_le hK S)
      exact ⟨S, hS, fun _ => hS⟩)
  exact h.trans (by simpa using Nat.mul_le_mul_left 64 g_one_hundred_forty_seven_le_ten)

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_ninety_four_le_640' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_ninety_four_le_640
