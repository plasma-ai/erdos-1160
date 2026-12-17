module

public import Erdos1160.ElementaryEightTwoActiveRepresentatives
import all Erdos1160.ElementaryEightTwoActiveRepresentatives
import all Erdos1160.ElementaryEightPairActions
import Mathlib.GroupTheory.PGroup

/-!
# Size of an elementary abelian binary action on the kernel of order eight

Conjugating a pair of distinct involutions makes the rest of the action
visible among the column tables centralizing the canonical pair.
-/

@[expose] public section

namespace Erdos1160

private abbrev CentralizingColumns (i : Fin 2) :=
  {z : Cols // IsInvolution z ∧
    columnProduct z involutionColumns = columnProduct involutionColumns z ∧
    columnProduct z (secondColumns i) = columnProduct (secondColumns i) z}

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private theorem card_centralizing_columns_le (i : Fin 2) :
    Nat.card (CentralizingColumns i) ≤ 4 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide +kernel

/-- Every subgroup of the automorphism group of the elementary group of
order eight whose elements square to one has at most four elements. -/
theorem elementary_eight_square_one_subgroup_card_le (H : Subgroup (MulAut ElementaryKernelEight))
    (hH : ∀ x : H, x ^ 2 = 1) : Nat.card H ≤ 4 := by
  classical
  let : Finite (MulAut ElementaryKernelEight) := Finite.of_injective
    (fun e : MulAut ElementaryKernelEight => (e : ElementaryKernelEight → ElementaryKernelEight))
    DFunLike.coe_injective
  let : Fintype H := Fintype.ofFinite H
  by_contra! hlarge
  have hthree : 2 < Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.mp hthree
  have hab : ∃ a b : H, a ≠ 1 ∧ b ≠ 1 ∧ b ≠ a := by
    by_cases hx : x = 1
    · exact ⟨y, z, fun hy => hxy (hx.trans hy.symm), fun hz => hxz (hx.trans hz.symm), hyz.symm⟩
    by_cases hy : y = 1
    · exact ⟨x, z, hx, fun hz => hyz (hy.trans hz.symm), hxz.symm⟩
    · exact ⟨x, y, hx, hy, hxy.symm⟩
  obtain ⟨a, b, ha, hb, hne⟩ := hab
  have hComm (u v : H) : Commute u.val v.val := by
    have hinv (w : H) : w⁻¹ = w :=
      (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hH w)).symm
    have h : u * v = v * u := by
      calc
        _ = (u * v)⁻¹ := (hinv _).symm
        _ = v⁻¹ * u⁻¹ := mul_inv_rev _ _
        _ = _ := by rw [hinv, hinv]
    exact congrArg Subtype.val h
  obtain ⟨e, i, ha', hb'⟩ := elementary_eight_commuting_involution_cover a.val b.val
    (congrArg Subtype.val (hH a)) (congrArg Subtype.val (hH b))
    (fun h => ha (Subtype.ext h)) (fun h => hb (Subtype.ext h))
    (fun h => hne (Subtype.ext h)) (hComm a b)
  let u := MulAut.conj e
  have hpri (x : H) : Commute (u x.val) elementaryEightPrimaryInvolution :=
    ha' ▸ (hComm x a).map u
  have hsec (x : H) : Commute (u x.val) (elementaryEightSecondaryInvolution i) := by
    have hc := (hComm x b).map u
    rcases hb' with h | h
    · exact h ▸ hc
    · have hc' := (h ▸ hc).eq
      unfold Commute SemiconjBy
      apply mul_left_cancel (a := elementaryEightPrimaryInvolution)
      calc
        _ = (elementaryEightPrimaryInvolution * u x.val) * elementaryEightSecondaryInvolution i :=
          (mul_assoc _ _ _).symm
        _ = (u x.val * elementaryEightPrimaryInvolution) * elementaryEightSecondaryInvolution i := by
          rw [(hpri x).eq]
        _ = u x.val * (elementaryEightPrimaryInvolution * elementaryEightSecondaryInvolution i) :=
          mul_assoc _ _ _
        _ = _ := hc'.trans (mul_assoc _ _ _)
  let f := u.trans tupleAut
  have haC : columns (tupleAut elementaryEightPrimaryInvolution) = involutionColumns := by
    rw [elementaryEightPrimaryInvolution, MulEquiv.apply_symm_apply, firstInvolution, columns_columnsAut]
  have hbC : columns (tupleAut (elementaryEightSecondaryInvolution i)) = secondColumns i := by
    rw [elementaryEightSecondaryInvolution, MulEquiv.apply_symm_apply, secondInvolution, columns_columnsAut]
  let code (x : H) : CentralizingColumns i := ⟨columns (f x.val), by
    refine ⟨columns_square _ (by rw [← map_pow, show x.val ^ 2 = 1 from congrArg Subtype.val (hH x),
      map_one]), ?_, ?_⟩
    · rw [← haC, ← columns_mul, ← columns_mul]
      exact congrArg columns ((hpri x).map tupleAut).eq
    · rw [← hbC, ← columns_mul, ← columns_mul]
      exact congrArg columns ((hsec x).map tupleAut).eq⟩
  have hcode : Function.Injective code := fun x y h =>
    Subtype.ext (f.injective (columns_injective (congrArg Subtype.val h)))
  exact (not_le_of_gt hlarge) ((Nat.card_le_card_of_injective code hcode).trans
    (card_centralizing_columns_le i))

/-- A nontrivial action of a binary coordinate group on the elementary
kernel of order eight has image of order two or four. -/
theorem elementary_eight_binary_action_range_card {d : ℕ}
    (φ : Multiplicative (Fin d → ZMod 2) →* MulAut ElementaryKernelEight) (hφ : φ ≠ 1) :
    Nat.card φ.range = 2 ∨ Nat.card φ.range = 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hsq (x : φ.range) : x ^ 2 = 1 := by
    obtain ⟨q, rfl⟩ := φ.rangeRestrict_surjective x
    have hq : q ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      funext i
      change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
      rw [two_nsmul]
      exact CharTwo.add_self_eq_zero _
    rw [← map_pow, hq, map_one]
  have hP : IsPGroup 2 φ.range := IsPGroup.of_exponent_dvd_pow (n := 1)
    (Monoid.exponent_dvd_of_forall_pow_eq_one hsq)
  have hle := elementary_eight_square_one_subgroup_card_le φ.range hsq
  have hne : φ.range ≠ ⊥ := fun h => hφ (MonoidHom.range_eq_bot_iff.mp h)
  have hlo := φ.range.one_lt_card_iff_ne_bot.mpr hne
  obtain ⟨j, hj⟩ := hP.exists_card_eq
  rw [hj] at hle hlo ⊢
  have hj' : j ≤ 2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hle
  interval_cases j <;> omega

end Erdos1160

/-- info: 'Erdos1160.elementary_eight_binary_action_range_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementary_eight_binary_action_range_card
