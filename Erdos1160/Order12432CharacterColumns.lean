module

public import Erdos1160.Order12432CharacterArithmetic
public import Erdos1160.PrimeOrbitFourierNorm
public import Erdos1160.PairedPrimeTraceRestriction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The three-element fusion orbits at order 12432
-/

@[expose] public section

open Finset

namespace Erdos1160.Order12432

open PairedPrime PrimeOrbit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def rep12432 : Fin 12 → ZMod 37 := ![1, 2, 3, 5, 6, 7, 9, 11, 14, 17, 18, 21]
private def mult12432 : Fin 3 → ZMod 37 := ![1, 10, 26]

private def exponent12432 : Option (Fin 12 × Fin 3) → ZMod 37
  | none => 0
  | some (i, j) => mult12432 j * rep12432 i

private theorem exponents_bijective : Function.Bijective exponent12432 := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem triple_sum (m : ZMod 37 → ℕ)
    (h : ∀ i u, m (mult12432 u * rep12432 i) = m (rep12432 i)) :
    ∑ a, m a = m 0 + 3 * ∑ i, m (rep12432 i) := by
  let e := Equiv.ofBijective exponent12432 exponents_bijective
  have he := e.sum_comp m
  change (∑ s, m (exponent12432 s)) = ∑ a, m a at he
  rw [← he, Fintype.sum_option, Fintype.sum_prod_type]
  simp [exponent12432, h, mul_sum]

private theorem col_indicator (a b : ZMod 37) (ha : a ≠ 0) :
    (if -b = a ∨ -b = 10*a ∨ -b = 26*a then (37 : ℂ) else 0) =
      ∑ i, if b = -(mult12432 i * a) then (37 : ℂ) else 0 := by
  have h : ∀ a b : ZMod 37, a ≠ 0 →
      (if -b = a ∨ -b = 10*a ∨ -b = 26*a then 37 else 0) =
        ∑ i, if b = -(mult12432 i * a) then (37 : ℕ) else 0 := by decide +kernel
  exact_mod_cast h a b ha

/-- The twelve orbits of length three on the nonidentity powers of a
self-centralizing element of order thirty-seven contradict character orthogonality. -/
theorem false_of_order12432_triple_fusion {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 12432) (x : G) (horder : orderOf x = 37)
    (hcent : ∀ a : ZMod 37, a ≠ 0 → Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 37)
    (hfusion : ∀ a b : ZMod 37, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = 10*a ∨ b = 26*a)) : False := by
  classical
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hx : x ^ 37 = 1 := horder ▸ pow_orderOf_eq_one x
  choose m hm using fun χ : Irr G => exists_trace_restriction χ x hx
  let t (χ : Irr G) (a : ZMod 37) := χ (x ^ a.val)
  have hstar (χ : Irr G) (b : ZMod 37) : starRingEnd ℂ (t χ (-b)) = t χ b := by
    simp only [t, hm, map_sum, map_mul, map_natCast, star_phase, neg_neg]
  have hcol (a b : ZMod 37) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, t χ a * t χ b = ∑ i, if b = -(mult12432 i*a) then (37 : ℂ) else 0 := by
    have h := Irr.second_orthogonality (x ^ a.val) (x ^ (-b).val)
    change (∑ χ, t χ a * starRingEnd ℂ (t χ (-b))) = _ at h
    simp_rw [hstar] at h
    rw [h, hcent a ha]
    simp only [hfusion a (-b) ha (neg_ne_zero.mpr hb)]
    exact col_indicator a b ha
  have hid (a : ZMod 37) (ha : a ≠ 0) : ∑ χ, (χ.degreeNat : ℂ) * t χ a = 0 := by
    have hne : x ^ a.val ≠ 1 := by
      intro h
      have hd := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [horder] at hd
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val 37).2 hd
    have hc : ¬ IsConj (x ^ a.val) 1 := fun h => hne (isConj_one_left.mp h)
    have h := Irr.second_orthogonality (x ^ a.val) 1
    simp only [ite_eq_right hc, Irr.degreeNat_spec, map_natCast] at h
    simpa only [t, mul_comm] using h
  have norm := norm_sub_multiplicities t m mult12432 hm hcol
  have hz : ∀ i u, ∑ j, orbitTerm (rep12432 i) (mult12432 u * rep12432 i) (mult12432 j) = 0 := by
    decide +kernel
  have hn : ∀ i, ∑ j, orbitTerm (0 : ZMod 37) (rep12432 i) (mult12432 j) = 4 := by decide +kernel
  have hl : ∀ i j, ∑ u, orbitTerm (rep12432 i) (rep12432 j) (mult12432 u) ≤ 2 := by decide +kernel
  have hconst (χ : Irr G) (i u) : m χ (mult12432 u * rep12432 i) = m χ (rep12432 i) := by
    have h := (norm (rep12432 i) (mult12432 u * rep12432 i)).trans (hz i u)
    have hle := (single_le_sum (fun χ _ => sq_nonneg ((m χ (rep12432 i) : ℤ) -
      m χ (mult12432 u * rep12432 i))) (mem_univ χ)).trans_eq h
    have he := (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    omega
  let m₀ (χ : Irr G) := m χ 0
  let M (i : Fin 12) (χ : Irr G) := m χ (rep12432 i)
  have hdegree (χ : Irr G) : χ.degreeNat = m₀ χ + 3 * ∑ i, M i χ := by
    have h := hm χ 0
    simp only [ZMod.val_zero, pow_zero, phase_zero_right, mul_one, Irr.degreeNat_spec] at h
    have hd : χ.degreeNat = ∑ j, m χ j := by exact_mod_cast h
    exact hd.trans (triple_sum (m χ) (hconst χ))
  have hvalue (χ : Irr G) (hM : ∀ i, M i χ = 0) : χ x = (m₀ χ : ℂ) := by
    have hzero (j : ZMod 37) (hj : j ≠ 0) : m χ j = 0 := by
      obtain ⟨s, rfl⟩ := exponents_bijective.surjective j
      rcases s with _ | ⟨i, u⟩
      · exact False.elim (hj rfl)
      · exact (hconst χ i u).trans (hM i)
    have heval := hm χ 1
    have hs : ∑ j, (m χ j : ℂ) * phase j 1 = (m χ 0 : ℂ) * phase (0 : ZMod 37) 1 := by
      apply sum_eq_single 0
      · intro j _ hj
        simp [hzero j hj]
      · simp
    have hone : (1 : ZMod 37).val = 1 := by decide
    simpa only [hone, pow_one, hs, phase_zero_left, mul_one] using heval
  have hweight (i : Fin 12) : ∑ χ, (χ.degreeNat : ℤ) * ((m₀ χ : ℤ) - M i χ) = 0 := by
    let v := rep12432 i
    have hv (χ : Irr G) := difference_coefficient (t χ) (m χ) (hm χ) v
    have hw := weight_of_identity_column t (fun χ => (χ.degreeNat : ℂ)) hid (-v)
    simp_rw [hv] at hw
    have hh (χ : Irr G) : (χ.degreeNat : ℂ) * (37 * ((m χ 0 : ℂ) - m χ v)) =
        37 * ((χ.degreeNat : ℂ) * ((m χ 0 : ℂ) - m χ v)) := by ring
    norm_num only [Nat.cast_ofNat] at hw
    simp_rw [hh] at hw
    rw [← mul_sum] at hw
    have hw' : ∑ χ, (χ.degreeNat : ℂ) * ((m χ 0 : ℂ) - m χ v) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (by norm_num)
    exact_mod_cast hw'
  let T : Irr G := Irr.one
  let X := {χ : Irr G // χ ≠ T}
  let w (i : Fin 12) (χ : Irr G) : ℤ := (m₀ χ : ℤ) - M i χ
  have hone : T.degreeNat = 1 := by
    have h : (T.degreeNat : ℂ) = 1 := by rw [← T.degreeNat_spec]; exact Irr.one_apply _
    exact_mod_cast h
  have hlinear (χ : Irr G) (hχ : χ.degreeNat = 1) : m₀ χ = 1 ∧ ∀ i, M i χ = 0 := by
    have h := hdegree χ
    have hs : ∑ i, M i χ = 0 := by omega
    refine ⟨by omega, fun i => ?_⟩
    have hi : M i χ ≤ ∑ j, M j χ :=
      single_le_sum (f := fun j : Fin 12 => M j χ) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hwone (i : Fin 12) : w i T = 1 := by
    obtain ⟨h₀, hm⟩ := hlinear T hone
    simp [w, h₀, hm]
  have hmin (χ : X) : 2 ≤ χ.val.degreeNat := by
    by_contra h
    have hp := χ.val.degreeNat_pos
    have hχ : χ.val.degreeNat = 1 := by omega
    obtain ⟨h₀, hm⟩ := hlinear χ.val hχ
    have hmem : x ∈ χ.val.ker := by
      apply (Irr.mem_ker_iff χ.val x).mpr
      rw [hvalue χ.val hm, h₀, χ.val.degreeNat_spec, hχ]
    rcases Subgroup.Normal.eq_bot_or_eq_top χ.val.ker with hk | hk
    · rw [hk, Subgroup.mem_bot] at hmem
      rw [hmem, orderOf_one] at horder
      contradiction
    · exact χ.property (Irr.eq_one_of_ker_eq_top χ.val hk)
  have hd (χ : X) : χ.val.degreeNat ∣ 12432 := by
    obtain ⟨d, hχ, hd⟩ := Irr.exists_degree_dvd_card χ.val
    have he : χ.val.degreeNat = d := by exact_mod_cast χ.val.degreeNat_spec.symm.trans hχ
    rwa [he, ← hG]
  have hdegSq : ∑ χ : Irr G, χ.degreeNat ^ 2 = 12432 := by
    have h := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec, hG] at h
    exact_mod_cast h
  have hmax (χ : X) : χ.val.degreeNat ≤ 111 := by
    have h := (single_le_sum (fun j _ => Nat.zero_le ((Irr.degreeNat j) ^ 2))
      (mem_univ χ.val)).trans_eq hdegSq
    by_contra! hhi
    have hs := Nat.pow_le_pow_left (show 112 ≤ χ.val.degreeNat by omega) 2
    omega
  apply false_of_order12432_signed_rows (fun χ : X => χ.val.degreeNat)
    (fun χ => ⟨hmin χ, hmax χ, hd χ⟩) (fun i χ => w i χ.val)
  · intro i
    have h : ∑ χ, w i χ ^ 2 = 4 := (norm 0 (rep12432 i)).trans (hn i)
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ => w i χ ^ 2) T, hwone] at h
    change ∑ χ : X, w i χ.val ^ 2 = 3
    linarith
  · intro i j
    have he (χ : Irr G) : (w i χ - w j χ)^2 = ((M i χ : ℤ) - M j χ)^2 := by simp only [w]; ring
    have h : ∑ χ : Irr G, (w i χ - w j χ)^2 ≤ 2 := by
      simp_rw [he]
      exact (norm (rep12432 i) (rep12432 j)).trans_le (hl i j)
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ => (w i χ - w j χ)^2) T, hwone, hwone] at h
    simpa using h
  · intro i
    have h : ∑ χ, (χ.degreeNat : ℤ) * w i χ = 0 := hweight i
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => (χ.degreeNat : ℤ) * w i χ) T,
      hwone, hone] at h
    change ∑ χ : X, (χ.val.degreeNat : ℤ) * w i χ.val = -1
    norm_num at h
    linarith
  · intro χ
    have h : (χ.val.degreeNat : ℤ) = (m₀ χ.val : ℤ) + 3 * ∑ i, (M i χ.val : ℤ) := by
      exact_mod_cast hdegree χ.val
    refine ⟨(m₀ χ.val : ℤ), ?_⟩
    simp only [w, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination h

end Erdos1160.Order12432
