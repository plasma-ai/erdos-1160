module

public import Erdos1160.CharacterClassMultiplication
public import Erdos1160.PairedPrimeTraceRestriction
public import Erdos1160.CharacterDegreeEdges
public import Erdos1160.External.Burnside.Burnside

@[expose] public section

open Finset Erdos1160.PairedPrime

namespace Erdos1160

private theorem character_product_sum_eq_zero {G : Type*} [Group G] [Fintype G] (t z : G)
    (hz : MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk z) = 0) :
    ∑ χ : Irr G, χ t ^ 2 / χ 1 * starRingEnd ℂ (χ z) = 0 := by
  classical
  let c := ConjClasses.mk t
  let e := ConjClasses.mk z
  have h := classMulCoeff_character_formula c c e
  have hout (χ : Irr G) (a : G) : χ (ConjClasses.mk a).out = χ a :=
    χ.toClassFunction.apply_eq_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk a).out_eq)
  change MonoidAlgebra.classMulCoeff G c c e = 0 at hz
  rw [hz, Nat.cast_zero, mul_zero] at h
  have hn : (Nat.card c.carrier : ℂ) ≠ 0 := by
    let : Nonempty c.carrier := ⟨⟨t, ConjClasses.mem_carrier_mk⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he := (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hn hn)
  change (∑ χ : Irr G, χ (ConjClasses.mk t).out * χ (ConjClasses.mk t).out *
    starRingEnd ℂ (χ (ConjClasses.mk z).out) / χ 1) = 0 at he
  simp_rw [hout] at he
  rw [← he]
  apply sum_congr rfl
  intro χ _
  ring

private theorem exists_character_of_zero_column_moments {G : Type*} [Group G] [Fintype G]
    (v : Irr G → ℤ) (V : Irr G → ℂ) (h1 : v Irr.one = 1) (hV1 : V Irr.one = 1)
    (hmin : ∀ χ : Irr G, χ ≠ Irr.one → 2 ≤ χ.degreeNat)
    (hnorm : ∑ χ, v χ ^ 2 = 3) (hdeg : ∑ χ, (χ.degreeNat : ℤ) * v χ = 0)
    (hlin : ∑ χ, V χ * (v χ : ℂ) = 0)
    (hquad : ∑ χ, (V χ ^ 2 / χ 1) * (v χ : ℂ) = 0) :
    ∃ χ : Irr G, χ ≠ Irr.one ∧ V χ = χ 1 := by
  classical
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
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => (χ.degreeNat : ℤ) * v χ) T, hone, h1] at hdeg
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
  rw [hsum, hV1] at hlin
  rw [hsum, hV1, show T 1 = 1 from Irr.one_apply _] at hquad
  have hda : a.val 1 ≠ 0 := by rw [a.val.degreeNat_spec]; exact Nat.cast_ne_zero.mpr a.val.degreeNat_pos.ne'
  have hdb : b.val 1 ≠ 0 := by rw [b.val.degreeNat_spec]; exact Nat.cast_ne_zero.mpr b.val.degreeNat_pos.ne'
  have hdb' : b.val 1 = a.val 1 + 1 := by
    rw [b.val.degreeNat_spec, a.val.degreeNat_spec, hab, Nat.cast_add, Nat.cast_one]
  have hb : V b.val = 1 + V a.val := by linear_combination -hlin
  field_simp [hda, hdb] at hquad
  rw [hdb', hb] at hquad
  have hsq : (V a.val - a.val 1) ^ 2 = 0 := by linear_combination hquad
  exact ⟨a.val, a.property, sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsq)⟩

theorem exists_product_on_paired_five_column {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (x : G) (hx : orderOf x = 5)
    (hcent : ∀ a : ZMod 5, a ≠ 0 → Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 5)
    (hfusion : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a))
    (t : G) (ht : t ≠ 1) (hdisj : ∀ a : ZMod 5, a ≠ 0 → ¬ IsConj t (x ^ a.val)) :
    ∃ a : ZMod 5, a ≠ 0 ∧ MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
      (ConjClasses.mk (x ^ a.val)) ≠ 0 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  by_contra! hzero
  obtain ⟨m, hm, hmneg, hmom⟩ := representation_columns (by decide : 2 < 5) x hx hcent hfusion
  let T (χ : Irr G) (a : ZMod 5) := χ (x ^ a.val)
  let v (χ : Irr G) : ℤ := (m χ 0 : ℤ) - m χ 1
  have heven (χ : Irr G) (a : ZMod 5) : T χ (-a) = T χ a := by
    by_cases ha : a = 0
    · simp [ha]
    exact (χ.toClassFunction.apply_eq_of_isConj
      ((hfusion a (-a) ha (neg_ne_zero.mpr ha)).2 (Or.inr rfl))).symm
  have hstar (χ : Irr G) (a : ZMod 5) : starRingEnd ℂ (T χ a) = T χ a := by
    calc
      starRingEnd ℂ (T χ a) = T χ (-a) := by
        change starRingEnd ℂ (χ (x ^ a.val)) = χ (x ^ (-a).val)
        simp only [hm, map_sum, map_mul, map_natCast, star_phase]
      _ = _ := heven χ a
  have hlinear (χ : Irr G) (hχ : χ.degreeNat = 1) : ∀ j : ZMod 5, m χ j = if j = 0 then 1 else 0 := by
    have hh := hm χ (0 : ZMod 5)
    simp only [ZMod.val_zero, pow_zero, Irr.degreeNat_spec, hχ, phase_zero_right, mul_one] at hh
    have hd : 1 = ∑ j, m χ j := by exact_mod_cast hh
    have hu : (univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide
    rw [hu] at hd
    repeat' rw [sum_insert (by decide)] at hd
    rw [sum_singleton] at hd
    have h4 : m χ 4 = m χ 1 := hmneg χ 1
    have h3 : m χ 3 = m χ 2 := hmneg χ 2
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · rw [ite_eq_left rfl]
      omega
    all_goals rw [ite_eq_right (by decide)]; omega
  have hone : (Irr.one : Irr G).degreeNat = 1 := by
    have he : ((Irr.one : Irr G).degreeNat : ℂ) = 1 := by rw [← Irr.degreeNat_spec, Irr.one_apply]
    exact_mod_cast he
  have hv1 : v Irr.one = 1 := by simp [v, hlinear Irr.one hone]
  have hmin (χ : Irr G) (hn : χ ≠ Irr.one) : 2 ≤ χ.degreeNat := by
    by_contra! h
    have hp := χ.degreeNat_pos
    have hdeg : χ.degreeNat = 1 := by omega
    have he := hm χ (1 : ZMod 5)
    simp only [show (1 : ZMod 5).val = 1 by decide, pow_one, hlinear χ hdeg] at he
    have hval : χ x = 1 := by simpa [Finset.sum_ite_eq', ite_mul, phase_zero_left] using he
    have hmem : x ∈ χ.ker := (Irr.mem_ker_iff χ x).mpr (by rw [hval, χ.degreeNat_spec, hdeg, Nat.cast_one])
    rcases Subgroup.Normal.eq_bot_or_eq_top χ.ker with hk | hk
    · rw [hk, Subgroup.mem_bot] at hmem
      simp [hmem] at hx
    · exact hn (Irr.eq_one_of_ker_eq_top χ hk)
  have hw (F : Irr G → ℂ) (hF : ∀ a : ZMod 5, a ≠ 0 → ∑ χ, F χ * T χ a = 0) :
      ∑ χ, F χ * (v χ : ℂ) = 0 := by
    have h := weight_of_identity_column T F hF (-1)
    have htrans (χ : Irr G) := difference_coefficient (T χ) (m χ) (hm χ) (1 : ZMod 5)
    simp_rw [htrans] at h
    have h' : (5 : ℂ) * (∑ χ, F χ * (v χ : ℂ)) = 0 := by
      rw [← h, mul_sum]
      apply sum_congr rfl
      intro χ _
      simp only [v, Int.cast_sub, Int.cast_natCast]
      ring
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  have hlin := hw (fun χ => χ t) (by
    intro a ha
    have he := Irr.second_orthogonality t (x ^ a.val)
    rw [ite_eq_right (hdisj a ha)] at he
    change (∑ χ : Irr G, χ t * starRingEnd ℂ (T χ a)) = 0 at he
    simpa only [hstar] using he)
  have hquad := hw (fun χ => χ t ^ 2 / χ 1) (by
    intro a ha
    have he := character_product_sum_eq_zero t (x ^ a.val) (hzero a ha)
    change (∑ χ : Irr G, χ t ^ 2 / χ 1 * starRingEnd ℂ (T χ a)) = 0 at he
    simpa only [hstar] using he)
  obtain ⟨hnorm, hweight⟩ := hmom (1 : ZMod 5) (by decide)
  obtain ⟨χ, hχ, he⟩ := exists_character_of_zero_column_moments v (fun χ => χ t) hv1
    (Irr.one_apply t) hmin hnorm hweight hlin hquad
  have htker := (Irr.mem_ker_iff χ t).mpr he
  rcases Subgroup.Normal.eq_bot_or_eq_top χ.ker with hk | hk
  · rw [hk, Subgroup.mem_bot] at htker
    exact ht htker
  · exact hχ (Irr.eq_one_of_ker_eq_top χ hk)

end Erdos1160
