module

public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.Sylow
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.OrderEightyOneAutomorphismOrder
import Erdos1160.PrimeMatrixActionCount
import Erdos1160.TernaryFrattiniRank
import Erdos1160.TernarySylowTwoWreath

/-!
# Automorphism bounds for kernels of order eighty-one

Sylow two-subgroups embed into the corresponding groups on the ternary
Frattini quotient. The elementary abelian kernel attains dimension four.
All other kernels have dimension at most three.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

local instance orderEightyOneInvolution_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance orderEightyOneInvolution_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem card_sylow_two_ternary_sq_eq_one_le_of_dim_le_three {d : ℕ} (hd : d ≤ 3)
    (P : Sylow 2 (GL (Fin d) (ZMod 3))) : Nat.card {p : P // p ^ 2 = 1} ≤ 12 := by
  by_cases hsmall : d ≤ 1
  · have hL : Nat.card (GL (Fin d) (ZMod 3)) ≤ 2 := by
      rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
      interval_cases d <;> decide +kernel
    exact (Finite.card_subtype_le _).trans ((Finite.card_subtype_le _).trans (hL.trans (by decide)))
  interval_cases d
  · obtain ⟨Q, _, hQ⟩ := exists_sylow_two_ternary_two
    exact ((card_square_eq_one_congr (P.equiv Q)).trans hQ).le.trans (by decide)
  · obtain ⟨Q, _, hQ⟩ := exists_sylow_two_ternary_three
    exact ((card_square_eq_one_congr (P.equiv Q)).trans hQ).le

/-- A Sylow two-subgroup of automorphisms has at most 52 elements
whose square is the identity, or 12 for a non-elementary kernel. -/
theorem order_eighty_one_aut_sylow_two_sq_eq_one_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 81) (S : Sylow 2 (MulAut N)) :
    Nat.card {s : S // s ^ 2 = 1} ≤ 52 ∧
      (¬ Nonempty (N ≃* Multiplicative (Fin 4 → ZMod 3)) →
        Nat.card {s : S // s ^ 2 = 1} ≤ 12) := by
  have h3 : IsPGroup 3 N := IsPGroup.of_card (n := 4) hN
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates h3
  obtain ⟨hd, he⟩ := order_eighty_one_frattini_dimension hN e
  obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding h3 S e
  let F : {s : S // s ^ 2 = 1} → {t : T // t ^ 2 = 1} :=
    fun s => ⟨f s.val, by rw [← map_pow, s.property, map_one]⟩
  have hF : Function.Injective F := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have hST := Nat.card_le_card_of_injective F hF
  refine ⟨hST.trans (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four hd T), fun h => ?_⟩
  have hne : d ≠ 4 := fun h4 => h (he h4)
  exact hST.trans (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_three (by omega) T)

/-- An order-81 group outside the elementary abelian class needs at most
three generators. -/
theorem rank_order_eighty_one_le_three_of_not_elementary {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 81) (hE : ¬ Nonempty (N ≃* Multiplicative (Fin 4 → ZMod 3))) :
    Group.rank N ≤ 3 := by
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank (IsPGroup.of_card (n := 4) hN)
  obtain ⟨hd, he⟩ := order_eighty_one_frattini_dimension hN e
  have hne : Group.rank N ≠ 4 := fun h => hE (he h)
  omega

/-- An automorphism of a non-elementary group of order 81 is determined by
its values on at most three generators. -/
theorem card_mulAut_order_eighty_one_le_of_not_elementary {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 81) (hE : ¬ Nonempty (N ≃* Multiplicative (Fin 4 → ZMod 3))) :
    Nat.card (MulAut N) ≤ 81 ^ 3 := by
  have h := card_mulAut_le_card_pow_rank N
  rw [hN] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (rank_order_eighty_one_le_three_of_not_elementary hN hE))

/-- The elementary abelian group of order 81 has 24,261,120 automorphisms. -/
theorem card_mulAut_elementary_ternary_eighty_one :
    Nat.card (MulAut (Multiplicative (Fin 4 → ZMod 3))) = 24261120 := by
  rw [Nat.card_congr (primeCoordinateMulAutEquivGL 3 4).toEquiv,
    Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order_eighty_one_aut_sylow_two_sq_eq_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_eighty_one_aut_sylow_two_sq_eq_one_le

/-- info: 'Erdos1160.card_mulAut_order_eighty_one_le_of_not_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_order_eighty_one_le_of_not_elementary

/-- info: 'Erdos1160.card_mulAut_elementary_ternary_eighty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_elementary_ternary_eighty_one
