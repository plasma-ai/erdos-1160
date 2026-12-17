module

public import Erdos1160.External.Burnside.Burnside
public import Erdos1160.PairedPrimeFourier

@[expose] public section

open Finset LinearMap Module

namespace Erdos1160.PairedPrime

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

theorem stdAddChar_nat (n : ℕ) :
    ZMod.stdAddChar (n : R) = ZMod.stdAddChar (1 : R) ^ n := by
  simpa [nsmul_eq_mul] using (ZMod.stdAddChar (N := p)).map_nsmul_eq_pow n 1

theorem primitive_root : IsPrimitiveRoot (ZMod.stdAddChar (1 : R)) p := by
  constructor
  · rw [← stdAddChar_nat (p := p)]
    rw [ZMod.natCast_self, AddChar.map_zero_eq_one]
  · intro l hl
    rw [← stdAddChar_nat, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at hl
    exact (ZMod.natCast_eq_zero_iff l p).mp (ZMod.injective_stdAddChar hl)

theorem phase_eq_pow (j a : R) :
    phase j a = (ZMod.stdAddChar (1 : R) ^ j.val) ^ a.val := by
  rw [← stdAddChar_nat, ZMod.natCast_zmod_val,
    ← (ZMod.stdAddChar (N := p)).map_nsmul_eq_pow]
  simp [phase, nsmul_eq_mul, mul_comm]

theorem star_phase (j a : R) : starRingEnd ℂ (phase j a) = phase j (-a) := by
  simp only [phase, mul_neg, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem sum_zmod_val {n : ℕ} [NeZero n] (F : ℕ → ℂ) :
    ∑ j : ZMod n, F j.val = ∑ j ∈ range n, F j := by
  cases n with
  | zero => exact False.elim ((NeZero.ne 0) rfl)
  | succ n => exact Fin.sum_univ_eq_sum_range F (n + 1)

/-- The single eigenspace decomposition for a representation computes its trace at every power. -/
theorem exists_trace_restriction {G : Type*} [Group G] [Fintype G] (χ : Irr G)
    (x : G) (hx : x ^ p = 1) :
    ∃ m : R → ℕ, ∀ a : R, χ (x ^ a.val) = ∑ j, (m j : ℂ) * phase j a := by
  classical
  obtain ⟨N, hN, hχ⟩ := χ.exists_simple'
  have := hN
  have hpow : (MonoidAlgebra.actionEnd (↥N) x) ^ p = 1 := by
    rw [← MonoidAlgebra.ofModule'_eq_actionEnd, ← map_pow, hx, map_one]
  obtain ⟨m, hm⟩ := Module.End.trace_eq_sum_zeta_pow_mul_natCast
    (NeZero.ne p) hpow primitive_root
  refine ⟨fun j => m j.val, fun a => ?_⟩
  calc
    χ (x ^ a.val) = trace ℂ (↥N) (MonoidAlgebra.actionEnd (↥N) (x ^ a.val)) := by
      have h := congrArg (fun φ : ClassFunction G => φ (x ^ a.val)) hχ
      simpa [MonoidAlgebra.moduleCharacter_apply] using h
    _ = trace ℂ (↥N) ((MonoidAlgebra.actionEnd (↥N) x) ^ a.val) := by
      rw [← MonoidAlgebra.ofModule'_eq_actionEnd, ← MonoidAlgebra.ofModule'_eq_actionEnd,
        map_pow]
    _ = _ := by
      rw [hm]
      simp_rw [phase_eq_pow]
      rw [sum_zmod_val (n := p) (fun j => (m j : ℂ) * (ZMod.stdAddChar (1 : R) ^ j) ^ a.val)]
      apply sum_congr rfl
      intro j _
      ring

theorem representation_columns (hp : 2 < p) {G : Type*} [Group G] [Fintype G]
    (x : G) (horder : orderOf x = p)
    (hcent : ∀ a : R, a ≠ 0 →
      Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = p)
    (hfusion : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) :
    ∃ m : Irr G → R → ℕ,
      (∀ χ a, χ (x ^ a.val) = ∑ j, (m χ j : ℂ) * phase j a) ∧
      (∀ χ t, m χ (-t) = m χ t) ∧
      ∀ t : R, t ≠ 0 →
        (∑ χ, ((m χ 0 : ℤ) - m χ t) ^ 2 = 3) ∧
        (∑ χ, (χ.degreeNat : ℤ) * ((m χ 0 : ℤ) - m χ t) = 0) := by
  classical
  have hx : x ^ p = 1 := horder ▸ pow_orderOf_eq_one x
  choose m hm using fun χ : Irr G => exists_trace_restriction χ x hx
  let T (χ : Irr G) (a : R) := χ (x ^ a.val)
  have heven (χ : Irr G) (a : R) : T χ (-a) = T χ a := by
    by_cases ha : a = 0
    · simp [ha]
    exact (χ.toClassFunction.apply_eq_of_isConj
      ((hfusion a (-a) ha (neg_ne_zero.mpr ha)).2 (Or.inr rfl))).symm
  have hstar (χ : Irr G) (a : R) : starRingEnd ℂ (T χ a) = T χ a := by
    calc
      starRingEnd ℂ (T χ a) = T χ (-a) := by
        change starRingEnd ℂ (χ (x ^ a.val)) = χ (x ^ (-a).val)
        simp only [hm, map_sum, map_mul, map_natCast, star_phase]
      _ = _ := heven χ a
  have hcol (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, T χ a * T χ b =
        (if b = a then (p : ℂ) else 0) + (if b = -a then (p : ℂ) else 0) := by
    have h := Irr.second_orthogonality (x ^ a.val) (x ^ b.val)
    change (∑ χ, T χ a * starRingEnd ℂ (T χ b)) = _ at h
    simp_rw [hstar] at h
    rw [h, hcent a ha]
    simp only [hfusion a b ha hb]
    have hne : a ≠ -a := fun he => add_self_ne_zero hp a ha ((add_eq_zero_iff_eq_neg).2 he)
    by_cases h₁ : b = a
    · subst b
      simp [hne]
    by_cases h₂ : b = -a
    · subst b
      simp [hne.symm]
    · simp [h₁, h₂]
  have hid (a : R) (ha : a ≠ 0) : ∑ χ, (χ.degreeNat : ℂ) * T χ a = 0 := by
    have hne : x ^ a.val ≠ 1 := by
      intro h
      have hd := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [horder] at hd
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val p).2 hd
    have hc : ¬ IsConj (x ^ a.val) 1 := fun h => hne (isConj_one_left.mp h)
    have h := Irr.second_orthogonality (x ^ a.val) 1
    simp only [ite_eq_right hc, Irr.degreeNat_spec, map_natCast] at h
    simpa only [T, mul_comm] using h
  refine ⟨m, hm, fun χ => multiplicity_neg (T χ) (m χ) (hm χ) (heven χ), ?_⟩
  intro t ht
  exact integer_row_identities hp T m (fun χ => χ.degreeNat) hm hcol hid ht

end Erdos1160.PairedPrime
