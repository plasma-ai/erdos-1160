module

public import Erdos1160.PairedPrimeTraceRestriction
import all Erdos1160.PairedPrimeFourier

/-!
# Fourier moments for the two order-six fusion orbits in a Sylow thirteen subgroup
-/

@[expose] public section

open Finset Erdos1160.PairedPrime

namespace Erdos1160.Order3120

local notation "R" => ZMod 13
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private def unitsSix : Finset R := univ.filter fun u => u ^ 6 = 1
private def rwgt (j : R) : ℤ := if j = 0 then 2 else if j = 1 ∨ j = 2 then -1 else 0
private def swgt (j : R) : ℤ := if j = 1 then 1 else if j = 2 then -1 else 0
private noncomputable def kernel (w : R → ℤ) (a : R) : ℂ := ∑ j, (w j : ℂ) * phase (-j) a
private def mass (w : R → ℤ) : ℤ :=
  ∑ u ∈ unitsSix, ∑ j : R, ∑ k : R, if j + k * u = 0 then w j * w k else 0

private theorem arithmetic : mass rwgt = 26 ∧ mass swgt = 2 ∧
    (∑ j : R, rwgt j) = 0 ∧ (∑ j : R, swgt j) = 0 := by decide +kernel

private theorem kernel_transform {X : Type*} [Fintype X] (T : X → R → ℂ) (w : R → ℤ)
    (m : X → R → ℕ) (hm : ∀ i a, T i a = ∑ j, (m i j : ℂ) * phase j a) (i : X) :
    ∑ a, kernel w a * T i a = 13 * ∑ j, (w j : ℂ) * (m i j : ℂ) := by
  simp only [kernel, sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  have h := invert_expansion (T i) (m i) (hm i) j
  calc
    _ = (w j : ℂ) * ∑ a, phase (-j) a * T i a := by simp only [mul_sum, mul_assoc]
    _ = _ := by rw [h]; ring

private theorem kernel_pairing (w : R → ℤ) (u : R) :
    ∑ a, kernel w a * kernel w (u * a) =
      13 * ∑ j : R, ∑ k : R, (if j + k * u = 0 then (w j : ℂ) * w k else 0) := by
  have he (j k a : R) : phase (-j) a * phase (-k) (u * a) = phase (-(j + k * u)) a := by
    have h : phase (-k) (u * a) = phase ((-k) * u) a := by simp [phase, mul_assoc]
    rw [h, phase_mul]
    congr 1
    ring
  calc
    _ = ∑ a : R, ∑ j : R, ∑ k : R, ((w j : ℂ) * w k) * phase (-(j + k * u)) a := by
      apply sum_congr rfl
      intro a _
      simp only [kernel, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      rw [← he]
      ring
    _ = ∑ j : R, ∑ k : R, ((w j : ℂ) * w k) * ∑ a : R, phase (-(j + k * u)) a := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      simp only [sum_phase, neg_eq_zero, mul_sum]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      split_ifs <;> ring

private theorem moments {X : Type*} [Fintype X] (d : X → ℕ) (T : X → R → ℂ) (m : X → R → ℕ)
    (hm : ∀ i a, T i a = ∑ j, (m i j : ℂ) * phase j a)
    (hcol : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      ∑ i, T i a * T i b = if a ^ 6 = b ^ 6 then 13 else 0)
    (hid : ∀ a : R, a ≠ 0 → ∑ i, (d i : ℂ) * T i a = 0) (w : R → ℤ) (hw : ∑ j, w j = 0) :
    (∑ i, (∑ j, w j * (m i j : ℤ)) ^ 2) = mass w ∧
      ∑ i, (d i : ℤ) * ∑ j, w j * (m i j : ℤ) = 0 := by
  classical
  have h0 : kernel w 0 = 0 := by
    simp only [kernel, phase_zero_right, mul_one]
    exact_mod_cast hw
  have hnorm : (∑ i, (∑ a, kernel w a * T i a) ^ 2) = (13 : ℂ) ^ 2 * (mass w : ℂ) := by
    rw [sum_square_transform]
    have hcollapse (a : R) : ∑ b, kernel w a * kernel w b * ∑ i, T i a * T i b =
        ∑ u ∈ unitsSix, (13 : ℂ) * (kernel w a * kernel w (u * a)) := by
      by_cases ha : a = 0
      · simp [ha, h0]
      have hscale := Equiv.sum_comp (Equiv.mulRight₀ a ha) (fun b : R =>
        kernel w a * kernel w b * ∑ i, T i a * T i b)
      rw [← hscale]
      simp only [Equiv.mulRight₀_apply, unitsSix, sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases hu : u = 0
      · simp [hu, h0]
      rw [hcol a (u * a) ha (mul_ne_zero hu ha), mul_pow]
      have he : a ^ 6 = u ^ 6 * a ^ 6 ↔ u ^ 6 = 1 := by
        constructor
        · intro h
          exact mul_right_cancel₀ (pow_ne_zero 6 ha) (h.symm.trans (one_mul _).symm)
        · simp +contextual
      by_cases h : u ^ 6 = 1
      · simp only [ite_eq_left h, ite_eq_left (he.mpr h)]
        ring
      · have hn : a ^ 6 ≠ u ^ 6 * a ^ 6 := fun h' => h (he.mp h')
        simp only [ite_eq_right h, ite_eq_right hn, mul_zero]
    simp_rw [hcollapse]
    rw [sum_comm]
    simp_rw [← mul_sum, kernel_pairing]
    simp only [mass, Int.cast_sum, Int.cast_ite, Int.cast_mul, Int.cast_zero, mul_sum]
    repeat' (apply sum_congr rfl; intro _ _)
    all_goals ring
  have hweight : ∑ i, (d i : ℂ) * ∑ a, kernel w a * T i a = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    by_cases ha : a = 0
    · simp [ha, h0]
    calc
      _ = kernel w a * ∑ i, (d i : ℂ) * T i a := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ = 0 := by rw [hid a ha, mul_zero]
  simp_rw [kernel_transform T w m hm, mul_pow] at hnorm
  rw [← mul_sum] at hnorm
  have hweight' : (13 : ℂ) * (∑ i, (d i : ℂ) * ∑ j, (w j : ℂ) * m i j) = 0 := by
    rw [mul_sum]
    rw [← hweight]
    apply sum_congr rfl
    intro i _
    rw [kernel_transform T w m hm]
    ring
  constructor
  · exact_mod_cast mul_left_cancel₀ (by norm_num : (13 : ℂ) ^ 2 ≠ 0) hnorm
  · exact_mod_cast (mul_eq_zero.mp hweight').resolve_left (by norm_num)

private theorem sum_thirteen {M : Type*} [AddCommMonoid M] (f : R → M) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
      (f 8 + (f 9 + (f 10 + (f 11 + f 12))))))))))) := by
  rw [show (univ : Finset R) = {0,1,2,3,4,5,6,7,8,9,10,11,12} by decide +kernel]
  repeat' rw [sum_insert (by decide)]
  rw [sum_singleton]

/-- The two nonidentity fusion orbits give two integral norm and degree identities. -/
theorem character_rows {G : Type*} [Group G] [Fintype G] (x : G) (horder : orderOf x = 13)
    (hcent : ∀ a : R, a ≠ 0 → Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 13)
    (hfusion : ∀ a b : R, a ≠ 0 → b ≠ 0 → (IsConj (x ^ a.val) (x ^ b.val) ↔ a ^ 6 = b ^ 6)) :
    ∃ a b c : Irr G → ℕ, (∀ χ, χ.degreeNat = a χ + 6 * (b χ + c χ)) ∧
      (∀ χ, b χ = 0 → c χ = 0 → χ x = (a χ : ℂ)) ∧
      (∑ χ, (2 * (a χ : ℤ) - b χ - c χ) ^ 2) = 26 ∧
      (∑ χ, ((b χ : ℤ) - c χ) ^ 2) = 2 ∧
      (∑ χ, (χ.degreeNat : ℤ) * (2 * (a χ : ℤ) - b χ - c χ)) = 0 ∧
      (∑ χ, (χ.degreeNat : ℤ) * ((b χ : ℤ) - c χ)) = 0 := by
  classical
  have hx : x ^ 13 = 1 := horder ▸ pow_orderOf_eq_one x
  choose m hm using fun χ : Irr G => exists_trace_restriction χ x hx
  let T (χ : Irr G) (a : R) := χ (x ^ a.val)
  have hmul (u : R) (hu : u ^ 6 = 1) (χ : Irr G) (a : R) : T χ (u * a) = T χ a := by
    by_cases ha : a = 0
    · simp [ha]
    have hn : u ≠ 0 := by rintro rfl; norm_num at hu
    exact χ.toClassFunction.apply_eq_of_isConj
      ((hfusion (u * a) a (mul_ne_zero hn ha) ha).2 (by rw [mul_pow, hu, one_mul]))
  have hstar (χ : Irr G) (a : R) : starRingEnd ℂ (T χ a) = T χ a := by
    calc
      starRingEnd ℂ (T χ a) = T χ (-a) := by
        change starRingEnd ℂ (χ (x ^ a.val)) = χ (x ^ (-a).val)
        simp only [hm, map_sum, map_mul, map_natCast, star_phase]
      _ = _ := by simpa using hmul (-1) (by norm_num) χ a
  have hcol (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, T χ a * T χ b = if a ^ 6 = b ^ 6 then 13 else 0 := by
    have h := Irr.second_orthogonality (x ^ a.val) (x ^ b.val)
    change (∑ χ, T χ a * starRingEnd ℂ (T χ b)) = _ at h
    simp_rw [hstar] at h
    rw [h, hcent a ha]
    simp only [hfusion a b ha hb, Nat.cast_ofNat]
  have hid (a : R) (ha : a ≠ 0) : ∑ χ, (χ.degreeNat : ℂ) * T χ a = 0 := by
    have hne : x ^ a.val ≠ 1 := by
      intro h
      have hd := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [horder] at hd
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val 13).2 hd
    have hc : ¬ IsConj (x ^ a.val) 1 := fun h => hne (isConj_one_left.mp h)
    have h := Irr.second_orthogonality (x ^ a.val) 1
    simp only [ite_eq_right hc, Irr.degreeNat_spec, map_natCast] at h
    simpa only [T, mul_comm] using h
  have hmrep (χ : Irr G) (t u : R) (hu : u ^ 6 = 1) : m χ (t * u) = m χ t := by
    have hn : u ≠ 0 := by rintro rfl; norm_num at hu
    have hs := Equiv.sum_comp (Equiv.mulLeft₀ u hn) (fun a : R => phase (-t) a * T χ a)
    change (∑ a, phase (-t) (u * a) * T χ (u * a)) = ∑ a, phase (-t) a * T χ a at hs
    have he (a : R) : phase (-t) (u * a) = phase (-(t * u)) a := by simp [phase, mul_assoc]
    simp only [he, hmul u hu χ] at hs
    rw [invert_expansion (T χ) (m χ) (hm χ) (t * u), invert_expansion (T χ) (m χ) (hm χ) t] at hs
    have hc : (m χ (t * u) : ℂ) = m χ t := mul_left_cancel₀ (by norm_num : (13 : ℂ) ≠ 0) hs
    exact_mod_cast hc
  have hshape (χ : Irr G) (j : R) : m χ j =
      if j = 0 then m χ 0 else if j ^ 6 = 1 then m χ 1 else m χ 2 := by
    by_cases hj : j = 0
    · simp [hj]
    by_cases hr : j ^ 6 = 1
    · simpa [hj, hr] using hmrep χ 1 j hr
    have hp : ∀ t : R, t ≠ 0 → t ^ 6 ≠ 1 → (t / 2) ^ 6 = 1 := by decide +kernel
    have he : ∀ t : R, 2 * (t / 2) = t := by decide +kernel
    simpa only [ite_eq_right hj, ite_eq_right hr, he] using hmrep χ 2 (j / 2) (hp j hj hr)
  have hr (χ : Irr G) : (∑ j, rwgt j * (m χ j : ℤ)) = 2 * (m χ 0 : ℤ) - m χ 1 - m χ 2 := by
    rw [sum_thirteen]
    simp +decide [rwgt]
    ring
  have hs (χ : Irr G) : (∑ j, swgt j * (m χ j : ℤ)) = (m χ 1 : ℤ) - m χ 2 := by
    rw [sum_thirteen]
    simp +decide [swgt]
    ring
  obtain ⟨hrn, hrw⟩ := moments (fun χ : Irr G => χ.degreeNat) T m hm hcol hid rwgt arithmetic.2.2.1
  obtain ⟨hsn, hsw⟩ := moments (fun χ : Irr G => χ.degreeNat) T m hm hcol hid swgt arithmetic.2.2.2
  simp only [hr, arithmetic.1] at hrn hrw
  simp only [hs, arithmetic.2.1] at hsn hsw
  refine ⟨fun χ => m χ 0, fun χ => m χ 1, fun χ => m χ 2, ?_, ?_, hrn, hsn, hrw, hsw⟩
  · intro χ
    have h := hm χ (0 : R)
    simp only [phase_zero_right, mul_one, ZMod.val_zero, pow_zero, Irr.degreeNat_spec] at h
    have hd : χ.degreeNat = ∑ j, m χ j := by exact_mod_cast h
    have hs' : (∑ j, m χ j) = ∑ j : R, (if j = 0 then m χ 0 else if j ^ 6 = 1 then m χ 1 else m χ 2) :=
      sum_congr rfl fun j _ => hshape χ j
    rw [hd, hs', sum_thirteen]
    simp +decide
    omega
  · intro χ hb hc
    have h := hm χ (1 : R)
    have he (j : R) : m χ j = if j = 0 then m χ 0 else 0 := by
      simpa [hb, hc] using hshape χ j
    calc
      χ x = ∑ j : R, (m χ j : ℂ) * phase j 1 := by
        simpa only [show (1 : R).val = 1 by decide, pow_one] using h
      _ = _ := by
        rw [sum_eq_single 0]
        · simp [phase_zero_left]
        · intro j _ hj
          simp [he j, hj]
        · simp

end Erdos1160.Order3120
