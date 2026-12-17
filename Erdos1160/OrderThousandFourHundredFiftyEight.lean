module

public import Erdos1160.OrderSevenHundredTwentyNine
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.TernarySylowTwoInvolutions
import Erdos1160.TwiceOddOrderCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Counting groups of order 1458

The normal subgroup of order 729 splits off a complement of order two.
Only the elementary abelian kernel has a Frattini quotient of dimension six.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

local instance order1458_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1458_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private abbrev ElementaryKernel := Multiplicative (Fin 6 → ZMod 3)

private theorem card_elementary_kernel : Nat.card ElementaryKernel = 729 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem mulEquiv_elementary_of_dim_six (K : FiniteGrp.{0})
    (hK : Nat.card K = 729) (e : (K ⧸ frattini K) ≃* ElementaryKernel) :
    Nonempty (K ≃* ElementaryKernel) := by
  have hsurj := QuotientGroup.mk'_surjective (frattini K)
  have heq : Nat.card K = Nat.card (K ⧸ frattini K) := by
    rw [hK, Nat.card_congr e.toEquiv, card_elementary_kernel]
  let eCard := (Finite.equivFin K).trans
    ((finCongr heq).trans (Finite.equivFin (K ⧸ frattini K)).symm)
  exact ⟨(MulEquiv.ofBijective (QuotientGroup.mk' (frattini K))
    ⟨(Finite.injective_iff_surjective_of_equiv eCard).mpr hsurj, hsurj⟩).trans e⟩

private theorem square_eq_one_le_of_card_kernel (K : FiniteGrp.{0})
    (hK : Nat.card K = 729) (S : Sylow 2 (MulAut K)) :
    Nat.card {a : S // a ^ 2 = 1} ≤ 8192 ∧
      (¬ Nonempty (K ≃* ElementaryKernel) → Nat.card {a : S // a ^ 2 = 1} ≤ 104) := by
  have hp : IsPGroup 3 K := IsPGroup.of_card (n := 6) hK
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hp
  have hd : d ≤ 6 := by
    have hdiv := prime_frattini_dimension_dvd_card e
    rw [hK] at hdiv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdiv
  obtain ⟨T, f, hf⟩ := frattini_sylow_gl_embedding (by decide : 3 ≠ 2) hp S e
  let g : {a : S // a ^ 2 = 1} → {a : T // a ^ 2 = 1} := fun x =>
    ⟨f x.1, by rw [← map_pow, x.2, map_one]⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  have hT : Nat.card T ≤ 8192 := by
    rw [T.card_eq_multiplicity, Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
    interval_cases d <;> decide +kernel
  refine ⟨(Nat.card_le_card_of_injective g hg).trans ((Finite.card_subtype_le _).trans hT), ?_⟩
  intro hnon
  have h5 : d ≤ 5 := by
    by_contra! h
    have h6 : d = 6 := by omega
    subst d
    exact hnon (mulEquiv_elementary_of_dim_six K hK e)
  exact (Nat.card_le_card_of_injective g hg).trans
    (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_five h5 T)

/-- At most 2,679,151,395,624 isomorphism classes have order 1458. -/
theorem g_order1458_le : g 1458 ≤ 2679151395624 := by
  let K₀ := FiniteGrp.of ElementaryKernel
  have hbound := g_two_mul_odd_le_of_sylow_with_exception
    (k := 729) (B := 104) (E := 8088) (by decide) K₀ card_elementary_kernel
    (fun K hK => ⟨default, square_eq_one_le_of_card_kernel K hK default⟩)
  exact hbound.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 104 g_seven_hundred_twenty_nine_le) 8088)

end Erdos1160

/-- info: 'Erdos1160.g_order1458_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1458_le
