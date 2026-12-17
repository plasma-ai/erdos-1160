module

public import Erdos1160.External.Burnside.CharacterArith

@[expose] public section

open Finset

namespace Erdos1160

theorem classMulCoeff_character_formula {G : Type*} [Group G] [Fintype G]
    (c d e : ConjClasses G) :
    (Nat.card G : ℂ) * MonoidAlgebra.classMulCoeff G c d e =
      (Nat.card c.carrier : ℂ) * Nat.card d.carrier *
        ∑ χ : Irr G, χ c.out * χ d.out * starRingEnd ℂ (χ e.out) / χ 1 := by
  classical
  let B (i : ConjClasses G) := (MonoidAlgebra.classMulCoeff G c d i : ℂ) * Nat.card i.carrier
  have hrow (χ : Irr G) :
      (Nat.card c.carrier : ℂ) * Nat.card d.carrier *
          (χ c.out * χ d.out * starRingEnd ℂ (χ e.out) / χ 1) =
        ∑ i, B i * (χ i.out * starRingEnd ℂ (χ e.out)) := by
    have hn : χ 1 ≠ 0 := by
      obtain ⟨m, hp, he⟩ := χ.exists_degree
      rw [he]
      exact Nat.cast_ne_zero.mpr hp.ne'
    have h := congrArg (fun z : ℂ => z * (χ 1 * starRingEnd ℂ (χ e.out))) (Irr.omega_mul χ c d)
    simp only [Irr.omega_eq, sum_mul] at h
    calc
      _ = ((Nat.card c.carrier : ℂ) * χ c.out / χ 1 *
          ((Nat.card d.carrier : ℂ) * χ d.out / χ 1)) * (χ 1 * starRingEnd ℂ (χ e.out)) := by
        field_simp
      _ = ∑ i : ConjClasses G, MonoidAlgebra.classMulCoeff G c d i *
          ((Nat.card i.carrier : ℂ) * χ i.out / χ 1) * (χ 1 * starRingEnd ℂ (χ e.out)) := h
      _ = _ := by
        apply sum_congr rfl
        intro i _
        dsimp [B]
        field_simp
  symm
  rw [mul_sum]
  simp_rw [hrow]
  rw [sum_comm]
  simp_rw [← mul_sum, Irr.second_orthogonality]
  rw [sum_eq_single e]
  · have hc := ConjClasses.nat_card_carrier_mul_card_centralizer e.out
    rw [show ConjClasses.mk e.out = e from e.out_eq] at hc
    simp only [ite_eq_left (IsConj.refl _), B]
    rw [mul_assoc, ← Nat.cast_mul, hc, mul_comm]
  · intro i _ hne
    have hn : ¬ IsConj i.out e.out := by
      intro h
      apply hne
      exact i.out_eq.symm.trans ((ConjClasses.mk_eq_mk_iff_isConj.mpr h).trans e.out_eq)
    rw [ite_eq_right hn, mul_zero]
  · simp

end Erdos1160
