module

public import Erdos1160.PrimeOrbitFourierNorm
public import Erdos1160.PairedPrimeFourier
public import Erdos1160.PairedPrimeTraceRestriction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The two fusion orbits at order 16320
-/

@[expose] public section

open Finset

namespace Erdos1160

open PairedPrime PrimeOrbit

private def rep16320 : Fin 2 → ZMod 17 := ![1, 3]
def mult16320 : Fin 8 → ZMod 17 := ![1, 2, 4, 8, 9, 13, 15, 16]

private def exponent16320 : Option (Fin 2 × Fin 8) → ZMod 17
  | none => 0
  | some (i, j) => mult16320 j * rep16320 i

private theorem exponents_bijective : Function.Bijective exponent16320 := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem octet_sum (m : ZMod 17 → ℕ)
    (h : ∀ i u, m (mult16320 u * rep16320 i) = m (rep16320 i)) :
    ∑ a, m a = m 0 + 8 * ∑ i, m (rep16320 i) := by
  let e := Equiv.ofBijective exponent16320 exponents_bijective
  have he := e.sum_comp m
  change (∑ s, m (exponent16320 s)) = ∑ a, m a at he
  rw [← he, Fintype.sum_option, Fintype.sum_prod_type]
  simp [exponent16320, h, mul_add]

private theorem col_indicator (a b : ZMod 17) (ha : a ≠ 0) :
    (if (∃ i : Fin 8, -b = mult16320 i * a) then (17 : ℂ) else 0) =
      ∑ i, if b = -(mult16320 i * a) then (17 : ℂ) else 0 := by
  have h : ∀ a b : ZMod 17, a ≠ 0 →
      (if (∃ i : Fin 8, -b = mult16320 i * a) then 17 else 0) =
        ∑ i, if b = -(mult16320 i * a) then (17 : ℕ) else 0 := by decide +kernel
  exact_mod_cast h a b ha

/-- The two orbits of length eight on the nonidentity powers of a
self-centralizing element of order seventeen contradict character orthogonality. -/
theorem false_of_order16320_octet_fusion {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 16320) (x : G) (horder : orderOf x = 17)
    (hcent : ∀ a : ZMod 17, a ≠ 0 → Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 17)
    (hfusion : ∀ a b : ZMod 17, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ ∃ i : Fin 8, b = mult16320 i * a)) : False := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hx : x ^ 17 = 1 := horder ▸ pow_orderOf_eq_one x
  choose m hm using fun χ : Irr G => exists_trace_restriction χ x hx
  let t (χ : Irr G) (a : ZMod 17) := χ (x ^ a.val)
  have hstar (χ : Irr G) (b : ZMod 17) : starRingEnd ℂ (t χ (-b)) = t χ b := by
    simp only [t, hm, map_sum, map_mul, map_natCast, star_phase, neg_neg]
  have hcol (a b : ZMod 17) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, t χ a * t χ b = ∑ i, if b = -(mult16320 i*a) then (17 : ℂ) else 0 := by
    have h := Irr.second_orthogonality (x ^ a.val) (x ^ (-b).val)
    change (∑ χ, t χ a * starRingEnd ℂ (t χ (-b))) = _ at h
    simp_rw [hstar] at h
    rw [h, hcent a ha]
    simp only [hfusion a (-b) ha (neg_ne_zero.mpr hb)]
    exact col_indicator a b ha
  have hid (a : ZMod 17) (ha : a ≠ 0) : ∑ χ, (χ.degreeNat : ℂ) * t χ a = 0 := by
    have hne : x ^ a.val ≠ 1 := by
      intro h
      have hd := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [horder] at hd
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val 17).2 hd
    have hc : ¬ IsConj (x ^ a.val) 1 := fun h => hne (isConj_one_left.mp h)
    have h := Irr.second_orthogonality (x ^ a.val) 1
    simp only [ite_eq_right hc, Irr.degreeNat_spec, map_natCast] at h
    simpa only [t, mul_comm] using h
  have norm := norm_sub_multiplicities t m mult16320 hm hcol
  have hz : ∀ i u, ∑ j, orbitTerm (rep16320 i) (mult16320 u * rep16320 i) (mult16320 j) = 0 := by
    decide +kernel
  have hn : ∀ i, ∑ j, orbitTerm (0 : ZMod 17) (rep16320 i) (mult16320 j) = 9 := by decide +kernel
  have hl : ∀ i j, ∑ u, orbitTerm (rep16320 i) (rep16320 j) (mult16320 u) ≤ 2 := by decide +kernel
  have hconst (χ : Irr G) (i u) : m χ (mult16320 u * rep16320 i) = m χ (rep16320 i) := by
    have h := (norm (rep16320 i) (mult16320 u * rep16320 i)).trans (hz i u)
    have hle := (single_le_sum (fun χ _ => sq_nonneg ((m χ (rep16320 i) : ℤ) -
      m χ (mult16320 u * rep16320 i))) (mem_univ χ)).trans_eq h
    have he := (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    omega
  let m₀ (χ : Irr G) := m χ 0
  let M (i : Fin 2) (χ : Irr G) := m χ (rep16320 i)
  have hdegree (χ : Irr G) : χ.degreeNat = m₀ χ + 8 * ∑ i, M i χ := by
    have h := hm χ 0
    simp only [ZMod.val_zero, pow_zero, phase_zero_right, mul_one, Irr.degreeNat_spec] at h
    have hd : χ.degreeNat = ∑ j, m χ j := by exact_mod_cast h
    exact hd.trans (octet_sum (m χ) (hconst χ))
  have hvalue (χ : Irr G) (hM : ∀ i, M i χ = 0) : χ x = (m₀ χ : ℂ) := by
    have hzero (j : ZMod 17) (hj : j ≠ 0) : m χ j = 0 := by
      obtain ⟨s, rfl⟩ := exponents_bijective.surjective j
      rcases s with _ | ⟨i, u⟩
      · exact False.elim (hj rfl)
      · exact (hconst χ i u).trans (hM i)
    have heval := hm χ 1
    have hs : ∑ j, (m χ j : ℂ) * phase j 1 = (m χ 0 : ℂ) * phase (0 : ZMod 17) 1 := by
      apply sum_eq_single 0
      · intro j _ hj
        simp [hzero j hj]
      · simp
    have hone : (1 : ZMod 17).val = 1 := by decide
    simpa only [hone, pow_one, hs, phase_zero_left, mul_one] using heval
  have hweight (i : Fin 2) : ∑ χ, (χ.degreeNat : ℤ) * ((m₀ χ : ℤ) - M i χ) = 0 := by
    let v := rep16320 i
    have hv (χ : Irr G) := difference_coefficient (t χ) (m χ) (hm χ) v
    have hw := weight_of_identity_column t (fun χ => (χ.degreeNat : ℂ)) hid (-v)
    simp_rw [hv] at hw
    have hh (χ : Irr G) : (χ.degreeNat : ℂ) * (17 * ((m χ 0 : ℂ) - m χ v)) =
        17 * ((χ.degreeNat : ℂ) * ((m χ 0 : ℂ) - m χ v)) := by ring
    norm_num only [Nat.cast_ofNat] at hw
    simp_rw [hh] at hw
    rw [← mul_sum] at hw
    have hw' : ∑ χ, (χ.degreeNat : ℂ) * ((m χ 0 : ℂ) - m χ v) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (by norm_num)
    exact_mod_cast hw'
  let T : Irr G := Irr.one
  let X := {χ : Irr G // χ ≠ T}
  let w (i : Fin 2) (χ : Irr G) : ℤ := (m₀ χ : ℤ) - M i χ
  have hone : T.degreeNat = 1 := by
    have h : (T.degreeNat : ℂ) = 1 := by rw [← T.degreeNat_spec]; exact Irr.one_apply _
    exact_mod_cast h
  have hlinear (χ : Irr G) (hχ : χ.degreeNat = 1) : m₀ χ = 1 ∧ ∀ i, M i χ = 0 := by
    have h := hdegree χ
    have hs : ∑ i, M i χ = 0 := by omega
    refine ⟨by omega, fun i => ?_⟩
    have hi : M i χ ≤ ∑ j, M j χ :=
      single_le_sum (f := fun j : Fin 2 => M j χ) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hwone (i : Fin 2) : w i T = 1 := by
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
  have hd (χ : X) : χ.val.degreeNat ∣ 16320 := by
    obtain ⟨d, hχ, hd⟩ := Irr.exists_degree_dvd_card χ.val
    have he : χ.val.degreeNat = d := by exact_mod_cast χ.val.degreeNat_spec.symm.trans hχ
    rwa [he, ← hG]
  have hdegSq : ∑ χ : Irr G, χ.degreeNat ^ 2 = 16320 := by
    have h := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec, hG] at h
    exact_mod_cast h
  have hmax (χ : X) : χ.val.degreeNat ≤ 127 := by
    have h := (single_le_sum (fun j _ => Nat.zero_le ((Irr.degreeNat j) ^ 2))
      (mem_univ χ.val)).trans_eq hdegSq
    by_contra! hhi
    have hs := Nat.pow_le_pow_left (show 128 ≤ χ.val.degreeNat by omega) 2
    omega
  have hnorm (i : Fin 2) : ∑ χ : X, w i χ.val ^ 2 = 8 := by
    have h : ∑ χ, w i χ ^ 2 = 9 := (norm 0 (rep16320 i)).trans (hn i)
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ => w i χ ^ 2) T, hwone] at h
    change ∑ χ : X, w i χ.val ^ 2 = 8
    linarith
  have hdist (i j : Fin 2) : ∑ χ : X, (w i χ.val - w j χ.val)^2 ≤ 2 := by
    have he (χ : Irr G) : (w i χ - w j χ)^2 = ((M i χ : ℤ) - M j χ)^2 := by simp only [w]; ring
    have h : ∑ χ : Irr G, (w i χ - w j χ)^2 ≤ 2 := by
      simp_rw [he]
      exact (norm (rep16320 i) (rep16320 j)).trans_le (hl i j)
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ => (w i χ - w j χ)^2) T, hwone, hwone] at h
    simpa using h
  have hweight_nontrivial (i : Fin 2) : ∑ χ : X, (χ.val.degreeNat : ℤ) * w i χ.val = -1 := by
    have h : ∑ χ, (χ.degreeNat : ℤ) * w i χ = 0 := hweight i
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => (χ.degreeNat : ℤ) * w i χ) T,
      hwone, hone] at h
    change ∑ χ : X, (χ.val.degreeNat : ℤ) * w i χ.val = -1
    norm_num at h
    linarith
  have hrow (χ : X) : 2 ∣ (χ.val.degreeNat : ℤ) * w 0 χ.val := by
    -- The two multiplicity differences have absolute value at most two
    -- and differ by at most one.
    have hb (i : Fin 2) : -2 ≤ w i χ.val ∧ w i χ.val ≤ 2 := by
      have hl := (single_le_sum (fun y _ => sq_nonneg (w i (y : X).val)) (mem_univ χ)).trans_eq (hnorm i)
      constructor
      · by_contra! h
        have hh : w i χ.val ≤ -3 := by omega
        nlinarith only [hl, hh, sq_nonneg (w i χ.val + 3)]
      · by_contra! h
        have hh : 3 ≤ w i χ.val := by omega
        nlinarith only [hl, hh, sq_nonneg (w i χ.val - 3)]
    have huv := (single_le_sum (fun y _ => sq_nonneg (w 0 (y : X).val - w 1 y.val)) (mem_univ χ)).trans (hdist 0 1)
    have hdeg : (χ.val.degreeNat : ℤ) + 8 * (w 0 χ.val + w 1 χ.val) = 17 * m₀ χ.val := by
      have hd' : (χ.val.degreeNat : ℤ) = (m₀ χ.val : ℤ) + 8 * ∑ i, (M i χ.val : ℤ) := by
        exact_mod_cast hdegree χ.val
      simp only [Fin.sum_univ_two] at hd'
      dsimp only [w]
      linarith
    let d : Fin 128 := ⟨χ.val.degreeNat, by have := hmax χ; omega⟩
    let u : Fin 5 := ⟨(w 0 χ.val + 2).toNat, by have := hb 0; omega⟩
    let v : Fin 5 := ⟨(w 1 χ.val + 2).toNat, by have := hb 1; omega⟩
    have hu : (u.val : ℤ) - 2 = w 0 χ.val := by dsimp [u]; have := hb 0; omega
    have hv : (v.val : ℤ) - 2 = w 1 χ.val := by dsimp [v]; have := hb 1; omega
    have htest : ∀ (d : Fin 128), 2 ≤ d.val → d.val ∣ 16320 → ∀ u v : Fin 5,
        ((u.val : ℤ) - v.val)^2 ≤ 2 →
        0 ≤ (d.val : ℤ) + 8 * ((u.val : ℤ) - 2 + (v.val - 2)) →
        17 ∣ (d.val : ℤ) + 8 * ((u.val : ℤ) - 2 + (v.val - 2)) →
        2 ∣ (d.val : ℤ) * (u.val - 2) := by decide +kernel
    have hc := htest d (hmin χ) (hd χ) u v
    rw [show (u.val : ℤ) - v.val = w 0 χ.val - w 1 χ.val by omega, hu, hv] at hc
    exact hc huv (by change 0 ≤ (χ.val.degreeNat : ℤ) + _; rw [hdeg]; positivity)
      ⟨_, hdeg⟩
  have htwo := Finset.dvd_sum (s := (univ : Finset X)) (fun χ _ => hrow χ)
  rw [hweight_nontrivial 0] at htwo
  exact (by decide : ¬ (2 : ℤ) ∣ -1) htwo

end Erdos1160

/-- info: 'Erdos1160.false_of_order16320_octet_fusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_order16320_octet_fusion
