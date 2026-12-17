module

public import Erdos1160.KleinColumn
public import Erdos1160.SchurConjugateSum

/-!
# Degrees on the involution section

The sum of the conjugacy classes in the section acts by an algebraic
integer. A coefficient of absolute value one forces the corresponding
degree to divide one quarter of the order.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G]

noncomputable def column (b : Irr G → ℤ) (x : G) : ℂ := ∑ χ, χ x * (b χ : ℂ)

theorem column_sum (b : Irr G → ℤ) (χ : Irr G) :
    ∑ g : G, χ g * starRingEnd ℂ (column b g) = (Nat.card G : ℂ) * b χ := by
  classical
  have he (ψ : Irr G) : ∑ g : G, χ g * starRingEnd ℂ (ψ g) =
      (Nat.card G : ℂ) * if χ = ψ then 1 else 0 := by
    have h := Irr.cfInner_eq χ ψ
    rw [ClassFunction.cfInner_def, Fintype.card_eq_nat_card] at h
    rw [← h, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)]
    rfl
  simp only [column, map_sum, map_mul, map_intCast, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, he]
  simp

theorem column_conj (b : Irr G → ℤ) {x y : G} (h : IsConj x y) : column b x = column b y := by
  apply sum_congr rfl
  exact fun χ _ => congrArg (fun z : ℂ => z * b χ) (χ.toClassFunction.apply_eq_of_isConj h)

theorem column_dvd {b : Irr G → ℤ} (hc : ∀ x, column b x = 4 ∨ column b x = 0)
    {m : ℕ} (hm : Nat.card G = 4 * m) (χ : Irr G) :
    (χ.degreeNat : ℤ) ∣ (m : ℤ) * b χ := by
  classical
  let f (c : ConjClasses G) := starRingEnd ℂ (column b c.out)
  have hint (c : ConjClasses G) : IsIntegral ℤ (f c / 4) := by
    unfold f
    rcases hc c.out with h | h
    · rw [h, map_ofNat, div_self (by norm_num : (4 : ℂ) ≠ 0)]
      exact isIntegral_one
    · rw [h, map_zero, zero_div]
      exact isIntegral_zero
  have hs : IsIntegral ℤ (∑ c : ConjClasses G, χ.omega c * (f c / 4)) :=
    IsIntegral.sum _ fun c _ => (χ.isIntegral_omega c).mul (hint c)
  refine int_dvd_of_integral_mul χ.degreeNat_pos hs ?_
  have h := column_sum b χ
  have hstep (g : G) : χ g * starRingEnd ℂ (column b g) =
      χ (ConjClasses.mk g).out * f (ConjClasses.mk g) := by
    have ho := (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk g).out_eq).symm
    unfold f
    rw [column_conj b ho, show χ g = χ (ConjClasses.mk g).out from
      χ.toClassFunction.apply_eq_of_isConj ho]
  simp_rw [hstep] at h
  rw [← sum_fiberwise' (univ : Finset G) ConjClasses.mk (fun c => χ c.out * f c), hm] at h
  have hne : (χ.degreeNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.degreeNat_pos.ne'
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  push_cast at h ⊢
  rw [← mul_assoc, ← h, mul_sum, mul_sum]
  apply sum_congr rfl
  intro c _
  have hcard : #{g : G | ConjClasses.mk g = c} = Nat.card c.carrier := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight fun g =>
      (ConjClasses.mem_carrier_iff_mk_eq (a := g) (b := c)).symm), Nat.card_eq_fintype_card]
  rw [sum_const, hcard, nsmul_eq_mul, Irr.omega_eq, Irr.degreeNat_spec]
  field_simp

end Erdos1160.Klein
