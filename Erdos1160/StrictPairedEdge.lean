module

public import Erdos1160.InvolutionCharacterCongruence
public import Erdos1160.PairedPrimeConstantProjection
import Erdos1160.CharacterDegreeEdges

/-! # Strict bounds on the involution trace for a pair of consecutive degrees -/

@[expose] public section

open Finset Erdos1160.PairedPrime

namespace Erdos1160

theorem strict_paired_prime_class_square_edge {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    {p k : ℕ} [Fact p.Prime] (hp : 2 < p) (hns : ¬ Group.IsSolvable G)
    (x t : G) (hx : orderOf x = p) (ht : orderOf t = 2)
    (hcent : ∀ a : ZMod p, a ≠ 0 → Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = p)
    (hfusion : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a))
    (hdisj : ∀ a : ZMod p, a ≠ 0 → ¬IsConj t (x ^ a.val))
    (hprod : ∀ a : ZMod p, a ≠ 0 → MonoidAlgebra.classMulCoeff G
      (ConjClasses.mk t) (ConjClasses.mk t)
      (ConjClasses.mk (x ^ a.val)) = k) :
    let c := Nat.card (Subgroup.centralizer ({t} : Set G))
    ∃ (d : ℕ) (b : ℤ), 2 ≤ d ∧ d ∣ Nat.card G ∧ d + 1 ∣ Nat.card G ∧ (d : ℤ) ≡ b [ZMOD 4] ∧
      -(d : ℤ) < b ∧ b < d ∧ (Nat.card G : ℤ) * (d - b) ^ 2 = (k : ℤ) * c ^ 2 * d * (d + 1) := by
  classical
  obtain ⟨m, hm, _, hmom⟩ := representation_columns hp x hx hcent hfusion
  let Y (χ : Irr G) (a : ZMod p) := χ (x ^ a.val)
  let v (χ : Irr G) : ℤ := (m χ 0 : ℤ) - m χ 1
  have hstar (χ : Irr G) (a : ZMod p) : starRingEnd ℂ (Y χ a) = Y χ a := by
    calc
      starRingEnd ℂ (Y χ a) = Y χ (-a) := by
        dsimp only [Y]
        simp only [hm, map_sum, map_mul, map_natCast, star_phase]
      _ = Y χ a := by
        by_cases ha : a = 0
        · simp [ha]
        · exact (χ.toClassFunction.apply_eq_of_isConj
            ((hfusion a (-a) ha (neg_ne_zero.mpr ha)).2 (Or.inr rfl))).symm
  let c := Nat.card (Subgroup.centralizer ({t} : Set G))
  let n := Nat.card G
  have h1 : v Irr.one = 1 := by
    have h := weight_of_constant_character_column x m hm (fun χ => if χ = Irr.one then 1 else 0) 1
      (by intro a _; simp [ite_mul, Irr.one_apply])
    have hh : (v Irr.one : ℂ) = 1 := by simpa [v, ite_mul] using h
    exact_mod_cast hh
  have hlin := weight_of_constant_character_column x m hm (fun χ => χ t) 0 (by
    intro a ha
    have he := Irr.second_orthogonality t (x ^ a.val)
    rw [ite_eq_right (hdisj a ha)] at he
    change (∑ χ : Irr G, χ t * starRingEnd ℂ (Y χ a)) = 0 at he
    simpa only [hstar] using he)
  have hquad := weight_of_constant_character_column x m hm (fun χ => (n : ℂ) * χ t ^ 2 / χ 1)
    ((k : ℂ) * (c : ℂ) ^ 2)
      (by intro a ha; rw [class_square_real_column t (x ^ a.val) (fun χ => hstar χ a), hprod a ha])
  change (∑ χ : Irr G, χ t * (v χ : ℂ)) = 0 at hlin
  change (∑ χ : Irr G, ((n : ℂ) * χ t ^ 2 / χ 1) * (v χ : ℂ)) = _ at hquad
  choose B hB hmod hlo hhi using fun χ : Irr G =>
    involution_character_value hns χ t (ht ▸ pow_orderOf_eq_one t)
  have hmin (χ : Irr G) (hχ : χ ≠ Irr.one) : 2 ≤ χ.degreeNat := by
    by_contra! hh
    have hD := χ.degreeNat_pos
    have hd : χ.degreeNat = 1 := by omega
    have hb := hmod χ
    change (χ.degreeNat : ℤ) % 4 = B χ % 4 at hb
    have h₁ := hlo χ
    have h₂ := hhi χ
    have hval : B χ = 1 := by omega
    have hmem : t ∈ χ.ker := by
      rw [Irr.mem_ker_iff, hB, hval, χ.degreeNat_spec, hd]
      norm_num
    rcases Subgroup.Normal.eq_bot_or_eq_top χ.ker with hk | hk
    · rw [hk, Subgroup.mem_bot] at hmem
      rw [hmem, orderOf_one] at ht
      contradiction
    · exact hχ (Irr.eq_one_of_ker_eq_top χ hk)
  obtain ⟨hnorm, hdeg⟩ := hmom (1 : ZMod p) one_ne_zero
  change ∑ χ : Irr G, v χ ^ 2 = 3 at hnorm
  change ∑ χ : Irr G, (χ.degreeNat : ℤ) * v χ = 0 at hdeg
  let T : Irr G := Irr.one
  let X := {χ : Irr G // χ ≠ T}
  have hone : T.degreeNat = 1 := by
    have he : (T.degreeNat : ℂ) = 1 := by rw [← T.degreeNat_spec]; exact Irr.one_apply _
    exact_mod_cast he
  have h2 : ∑ χ : X, v χ.val ^ 2 = 2 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ => v χ ^ 2) T] at hnorm
    change v T = 1 at h1
    rw [h1] at hnorm
    linarith
  have hw : ∑ χ : X, (χ.val.degreeNat : ℤ) * v χ.val = -1 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => (χ.degreeNat : ℤ) * v χ) T,
      hone, h1] at hdeg
    change (↑(1 : ℕ) : ℤ) * 1 + (∑ χ : X, (χ.val.degreeNat : ℤ) * v χ.val) = 0 at hdeg
    omega
  obtain ⟨a, b, hab, hv⟩ := exists_character_degree_edge (fun χ : X => χ.val.degreeNat)
    (fun χ => hmin χ.val χ.property) (fun χ : X => v χ.val) h2 hw
  have hsum (F : Irr G → ℂ) :
      ∑ χ, F χ * (v χ : ℂ) = F T + F a.val - F b.val := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => F χ * (v χ : ℂ)) T, h1]
    change F T * (↑(1 : ℤ) : ℂ) + (∑ χ : X, F χ.val * (v χ.val : ℂ)) = _
    simp_rw [hv, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, mul_ite]
    have hdelta (q : X) : (∑ x : X, if q = x then F x.val else 0) = F q.val := by
      rw [sum_eq_single q]
      · simp
      · intro x _ hne
        rw [ite_eq_right (Ne.symm hne)]
      · simp
    simp [sum_sub_distrib, add_sub_assoc, hdelta]
  rw [hsum, show T t = 1 from Irr.one_apply t] at hlin
  rw [hsum, show T t = 1 from Irr.one_apply t, show T 1 = 1 from Irr.one_apply _] at hquad
  have he : B b.val = B a.val + 1 := by
    have hh : (B b.val : ℂ) = (B a.val : ℂ) + 1 := by
      rw [← hB, ← hB]
      linear_combination -hlin
    exact_mod_cast hh
  have ddiv (χ : Irr G) : χ.degreeNat ∣ n := by
    obtain ⟨d, hχ, hd⟩ := Irr.exists_degree_dvd_card χ
    have hed : χ.degreeNat = d := by exact_mod_cast χ.degreeNat_spec.symm.trans hχ
    rwa [hed]
  have hne := nonprincipal_norm_ne_degree hns a.property
    (show t ≠ 1 by rintro rfl; simp at ht)
  rw [hB] at hne
  have h₁ := lt_of_le_of_ne (hlo a.val) (fun h => hne (by rw [← h]; simp))
  have h₂ := lt_of_le_of_ne (hhi a.val) (fun h => hne (by rw [h]; simp))
  refine ⟨a.val.degreeNat, B a.val, hmin _ a.property, ddiv _, hab ▸ ddiv b.val, hmod _,
    h₁, h₂, ?_⟩
  simp only [one_pow, mul_one, div_one, hB, he, Irr.degreeNat_spec, hab,
    Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one] at hquad
  have hda : (a.val.degreeNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.val.degreeNat_pos.ne'
  have hdb : (a.val.degreeNat : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : a.val.degreeNat + 1 ≠ 0)
  field_simp [hda, hdb] at hquad
  have hout : (n : ℂ) * ((a.val.degreeNat : ℂ) - B a.val) ^ 2 =
      (k : ℂ) * (c : ℂ) ^ 2 * a.val.degreeNat * (a.val.degreeNat + 1) := by
    linear_combination hquad
  exact_mod_cast hout

end Erdos1160
