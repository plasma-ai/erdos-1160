module

public import Erdos1160.ElementaryExtensionSquareNorm
public import Erdos1160.RankFiveNonabelianFrattiniCount

import all Erdos1160.ElementaryExtensionCenterBound
import all Erdos1160.RankFiveNonabelianFrattiniCount
import Erdos1160.ElementaryBinaryWordChart

/-!
# Extension counts with normalized squares

The marked action determines the inner automorphism of every swap. After
normalizing the square coefficients, the swap fibres give a center bound.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Subgroup
open scoped BigOperators

namespace Erdos1160

/-- Square representatives and central swap fibres bound the number of
extension classes at a fixed marked action. -/
theorem gWith_elementary_extension_chart_normalized_square_le
    {N Q ι : Type} [Group N] [Group Q] [Finite N] [Fintype ι] [LinearOrder ι]
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (α : ι → MulAut N) (A : ι → Set N)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : ι → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = α i) ∧
        (∀ i, ∃ a : A i, x i ^ 2 = S.inl a) ∧
        ∀ i j, Commute (S.rightHom (x i)) (S.rightHom (x j))) :
    gWith P n ≤ (∏ i : ι, Nat.card (A i)) *
      Nat.card (center N) ^ Fintype.card (ElementarySwapPosition ι) := by
  let B (p : ElementarySwapPosition ι) : Set N := {b |
    MulAut.conj b = (α p.val.2 * α p.val.1) * (α p.val.1 * α p.val.2)⁻¹}
  have hdata : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : ι → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = α i) ∧
        (∀ i, ∃ a : A i, x i ^ 2 = S.inl a) ∧
        ∀ p : ElementarySwapPosition ι, ∃ b : B p,
          x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2) := by
    intro E hE he
    obtain ⟨S, x, hbij, hact, hsq, hcomm⟩ := hP E hE he
    refine ⟨S, x, hbij, hact, hsq, ?_⟩
    rintro ⟨⟨i, j⟩, hij⟩
    have hmem : x j * x i * (x i * x j)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul,
        (hcomm j i).eq, mul_inv_cancel]
    obtain ⟨b, hb⟩ := hmem
    refine ⟨⟨b, ?_⟩, ?_⟩
    · change MulAut.conj b = (α j * α i) * (α i * α j)⁻¹
      rw [← extension_conjAct_inl S b, hb, map_mul, map_inv, map_mul, map_mul, hact, hact]
    · change x j * x i = S.inl b * (x i * x j)
      rw [hb, inv_mul_cancel_right]
  calc
    _ ≤ (∏ i : ι, Nat.card (A i)) * (∏ p : ElementarySwapPosition ι, Nat.card (B p)) :=
      gWith_elementary_extension_chart_le P n α A B hdata
    _ ≤ (∏ i : ι, Nat.card (A i)) * (∏ _ : ElementarySwapPosition ι, Nat.card (center N)) :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod fun _ _ => card_conjugation_fibre_le _)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

private theorem marked_rank_five_chart_classes_le_of_center_eight_non_elementary
    {N : Type} [Group N] [Finite N] (n : ℕ) (α : Fin 5 → MulAut N)
    (hZ : Nat.card (center N) = 8) (hZsq : ∃ z : center N, (z : N) ^ 2 ≠ 1) :
    gWith (MarkedRankFiveExtension α) n ≤ 4 ^ 5 * 8 ^ 10 := by
  choose A hA hnorm using fun i => exists_normalized_elementary_square_set_le_four (α i) hZ hZsq
  have h := gWith_elementary_extension_chart_normalized_square_le
    (MarkedRankFiveExtension α) n α A (by
      rintro E _ ⟨S, x, hx, hact⟩
      have hs (i : Fin 5) : ∃ y : E, S.rightHom y = S.rightHom (x i) ∧
          S.conjAct y = α i ∧ ∃ a : A i, y ^ 2 = S.inl a :=
        exists_elementaryExtension_lift_with_normalized_square S (x i) (α i) (hact i)
          (binaryFive_square (S.rightHom (x i))) (A i) (hnorm i)
      choose y hy hyact hysq using hs
      exact ⟨S, y, elementaryExtensionWord_bijective_of_binary_lifts S y
        (fun i => (hy i).trans (hx i)), hyact, hysq, fun _ _ => mul_comm _ _⟩)
  have hprod : (∏ i : Fin 5, Nat.card (A i)) ≤ 4 ^ 5 := by
    calc
      _ ≤ ∏ _ : Fin 5, (4 : ℕ) := Finset.prod_le_prod fun i _ => hA i
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hZ, show Fintype.card (ElementarySwapPosition (Fin 5)) = 10 by decide +kernel] at h
  exact h.trans (Nat.mul_le_mul_right _ hprod)

end Erdos1160

/-- info: 'Erdos1160.gWith_elementary_extension_chart_normalized_square_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_extension_chart_normalized_square_le
