module

public import Erdos1160.HigmanThirdLayerRankOneCount

import Mathlib.Tactic.Group

/-!
# Active coefficients of the rank-five order-128 charts

The active lift conjugates the lower lift by the central involution.
Commutation with the square of an active element determines the leading
coefficients of its square and its commutators with the passive lifts.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

private theorem single_lower_word (z : G) (y : Fin 1 → G) (w : ThirdLayerCoordinate 1) :
    thirdLayerWord z y w = y 0 ^ (w.1 0).val * z ^ w.2.val := by
  simp [thirdLayerWord, bitWord]

private theorem commutator_mul_of_central (a u v : G) (h : ⁅a, v⁆ ∈ center G) :
    ⁅a, u * v⁆ = ⁅a, u⁆ * ⁅a, v⁆ := by
  have h' : Commute u ⁅a, v⁆ := mem_center_iff.mp h u
  have hc : u * ⁅a, v⁆ * u⁻¹ = ⁅a, v⁆ := by
    rw [h'.eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a, u⁆, mul_assoc ⁅a, u⁆, hc]

private theorem commutator_single_lower_word {a z : G} (y : Fin 1 → G)
    (hz : z ∈ center G) (ha : ⁅a, y 0⁆ = z) (w : ThirdLayerCoordinate 1) :
    ⁅a, thirdLayerWord z y w⁆ = z ^ (w.1 0).val := by
  have hc : Commute a z := mem_center_iff.mp hz a
  have hy : Commute (y 0) ⁅a, y 0⁆ := ha.symm ▸ mem_center_iff.mp hz (y 0)
  have he := (hc.pow_right w.2.val).commutator_eq
  rw [single_lower_word, commutator_mul_of_central a _ _
    (he.symm ▸ (center G).one_mem), he, mul_one, ← hy.commutatorElement_pow_right, ha]

private theorem active_commutator_eq {c : ThirdLayerRelatorData 5 1} (q : ThirdLayerChart c G)
    {t : ℕ} (hr : RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c) :
    ⁅q.x 0, q.y 0⁆ = q.z := by
  rw [q.action_eq, hr.1]
  have h : (diagonalCommutatorPairing (by decide : 1 ≤ 1) (0 : Fin 5)
      (Pi.single (0 : Fin 1) 1)).val = 1 := by decide
  rw [h, pow_one]

private theorem passive_commutator_eq {c : ThirdLayerRelatorData 5 1} (q : ThirdLayerChart c G)
    {t : ℕ} (hr : RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c)
    {j : Fin 5} (hj : 0 < j.val) : ⁅q.x j, q.y 0⁆ = 1 := by
  rw [q.action_eq, hr.1]
  have h : ¬ j.val < 1 := by omega
  simp [diagonalCommutatorPairing, h]

private theorem active_leading_zero {c : ThirdLayerRelatorData 5 1} (q : ThirdLayerChart c G)
    {t : ℕ} (hr : RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c) (hz : q.z ≠ 1) :
    (c.coeff ⟨(0, 0), le_rfl⟩).1 0 = 0 := by
  have h := commutator_single_lower_word q.y q.central_z (active_commutator_eq q hr)
    (c.coeff ⟨(0, 0), le_rfl⟩)
  rw [← q.upper_square 0, ((Commute.refl (q.x 0)).pow_right 2).commutator_eq] at h
  rcases zmod_two_cases ((c.coeff ⟨(0, 0), le_rfl⟩).1 0) with h0 | h1
  · exact h0
  · rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one] at h
    exact (hz h.symm).elim

/-- The leading bit of the active square vanishes, and the leading bit
of each active-passive commutator is the leading bit of its passive square. -/
theorem rankFive_active_leading_bits {c : ThirdLayerRelatorData 5 1} (q : ThirdLayerChart c G)
    {t : ℕ} (hr : RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c) (hz : q.z ≠ 1) :
    (c.coeff ⟨(0, 0), le_rfl⟩).1 0 = 0 ∧
      ∀ (j : Fin 5), 0 < j.val →
        (c.coeff ⟨(0, j), Fin.zero_le _⟩).1 0 = (c.coeff ⟨(j, j), le_rfl⟩).1 0 := by
  have hs := active_leading_zero q hr hz
  refine ⟨hs, ?_⟩
  intro j hj
  let a := q.x 0
  let b := q.x j
  let u := c.coeff ⟨(0, j), Fin.zero_le _⟩
  let v := c.coeff ⟨(j, j), le_rfl⟩
  have haq : ⁅a * b, q.y 0⁆ = q.z := by
    rw [commutatorElement_mul_left_eq_conj_mul, passive_commutator_eq q hr hj,
      active_commutator_eq q hr]
    simp
  have hasq : a ^ 2 = q.z ^ (c.coeff ⟨(0, 0), le_rfl⟩).2.val := by
    rw [q.upper_square 0, single_lower_word, hs, ZMod.val_zero, pow_zero, one_mul]
  have hasq_center : a ^ 2 ∈ center G :=
    hasq.symm ▸ (center G).pow_mem q.central_z _
  have hword_u : ⁅a, b⁆ = thirdLayerWord q.z q.y u :=
    q.upper_comm ⟨(0, j), Fin.zero_le _⟩ (show (0 : Fin 5) < j from hj)
  have hword_v : b ^ 2 = thirdLayerWord q.z q.y v := q.upper_square j
  have hsq : (a * b) ^ 2 = ⁅a, b⁆ * (a ^ 2 * b ^ 2) := by
    have hcomm : b * a ^ 2 = a ^ 2 * b := mem_center_iff.mp hasq_center b
    calc
      (a * b) ^ 2 = ⁅a, b⁆ * (b * a ^ 2 * b) := by
        rw [pow_two (a * b)]
        simp only [commutatorElement_def]
        group
      _ = _ := by rw [hcomm, mul_assoc, ← pow_two]
  have hu : ⁅a * b, ⁅a, b⁆⁆ = q.z ^ (u.1 0).val :=
    hword_u.symm ▸ commutator_single_lower_word q.y q.central_z haq u
  have hv : ⁅a * b, b ^ 2⁆ = q.z ^ (v.1 0).val :=
    hword_v.symm ▸ commutator_single_lower_word q.y q.central_z haq v
  have hcen_v : ⁅a * b, b ^ 2⁆ ∈ center G := hv.symm ▸ (center G).pow_mem q.central_z _
  have hcen_a : ⁅a * b, a ^ 2⁆ = 1 :=
    (show Commute (a * b) (a ^ 2) from mem_center_iff.mp hasq_center _).commutator_eq
  have hcen_av : ⁅a * b, a ^ 2 * b ^ 2⁆ = q.z ^ (v.1 0).val := by
    rw [commutator_mul_of_central _ _ _ hcen_v, hcen_a, one_mul, hv]
  have hcen := hcen_av.symm ▸ (center G).pow_mem q.central_z (v.1 0).val
  have hprod : q.z ^ (u.1 0).val * q.z ^ (v.1 0).val = 1 := by
    rw [← hu, ← hcen_av, ← commutator_mul_of_central _ _ _ hcen, ← hsq]
    exact ((Commute.refl (a * b)).pow_right 2).commutator_eq
  rcases zmod_two_cases (u.1 0) with hu' | hu' <;>
    rcases zmod_two_cases (v.1 0) with hv' | hv' <;>
    change u.1 0 = v.1 0 <;>
    rw [hu', hv']
  all_goals
    rw [hu', hv', ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl,
      pow_zero, pow_one] at hprod
    exact False.elim (hz (by simpa only [one_mul, mul_one] using hprod))

private theorem central_bit_mul {z : G} (hz : z ^ 2 = 1) (a b : ZMod 2) :
    z ^ a.val * z ^ b.val = z ^ (a + b).val := by
  rcases zmod_two_cases a with rfl | rfl <;>
    rcases zmod_two_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · simpa only [show (1 : ZMod 2).val = 1 from rfl, pow_one,
      show (1 + 1 : ZMod 2) = 0 by decide, ZMod.val_zero, pow_zero, pow_two] using hz

private theorem single_lower_word_mul_bit {z : G} (hz : z ^ 2 = 1)
    (y : Fin 1 → G) (w : ThirdLayerCoordinate 1) (b : ZMod 2) :
    thirdLayerWord z y w * z ^ b.val = thirdLayerWord z y (w.1, w.2 + b) := by
  rw [single_lower_word, single_lower_word, mul_assoc, central_bit_mul hz]

private abbrev firstPair (j : Fin 5) : Idx 5 := ⟨(0, j), Fin.zero_le _⟩

private def rankFive_fold (c : ThirdLayerRelatorData 5 1) (j : Fin 5) : ZMod 2 :=
  if j = 0 then 0 else (c.coeff (firstPair j)).2

private def rankFive_normalized_data (c : ThirdLayerRelatorData 5 1) : ThirdLayerRelatorData 5 1 :=
  { c with
    coeff := fun p =>
      if p.1.1 = p.1.2 then
        ((c.coeff p).1, (c.coeff p).2 + c.lowerSquare 0 * rankFive_fold c p.1.1)
      else if p.1.1 = 0 then ((c.coeff p).1, 0)
      else c.coeff p }

/-- Multiplying a passive lift by the lower lift changes the high bit of its
commutator with the active lift. The passive-passive coefficients remain fixed. -/
theorem rankFive_normalize_active_commutators {c : ThirdLayerRelatorData 5 1}
    (q : ThirdLayerChart c G) {t : ℕ}
    (hr : RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c) :
    ∃ (c' : ThirdLayerRelatorData 5 1) (q' : ThirdLayerChart c' G),
      RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c' ∧ q'.z = q.z ∧
        ∀ j : Fin 5, 0 < j.val → (c'.coeff ⟨(0, j), Fin.zero_le _⟩).2 = 0 := by
  let c' := rankFive_normalized_data c
  let x (j : Fin 5) := q.x j * q.y 0 ^ (rankFive_fold c j).val
  have hx0 : x 0 = q.x 0 := by simp [x, rankFive_fold]
  have hpass {j : Fin 5} (hj : j ≠ 0) : Commute (q.x j) (q.y 0) := by
    apply commutatorElement_eq_one_iff_commute.mp
    apply passive_commutator_eq q hr
    have hval : j.val ≠ 0 := fun h => hj (Fin.ext h)
    omega
  have hsq (j : Fin 5) :
      (q.y 0 ^ (rankFive_fold c j).val) ^ 2 =
        q.z ^ (c.lowerSquare 0 * rankFive_fold c j).val := by
    rcases zmod_two_cases (rankFive_fold c j) with h0 | h1
    · simp [h0]
    · simpa only [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one, mul_one]
        using q.lower_square 0
  have hcomm_word (v : ZMod 2) : ⁅q.x 0, q.y 0 ^ v.val⁆ = q.z ^ v.val := by
    have hcomm : Commute (q.y 0) ⁅q.x 0, q.y 0⁆ := by
      rw [active_commutator_eq q hr]
      exact mem_center_iff.mp q.central_z _
    rw [← hcomm.commutatorElement_pow_right, active_commutator_eq q hr]
  have hgen : closure (Set.range (thirdLayerGenerators q.z q.y x)) = ⊤ := by
    let S := closure (Set.range (thirdLayerGenerators q.z q.y x))
    have hzS : q.z ∈ S := subset_closure ⟨(0 : Fin 7), rfl⟩
    have hyS (j : Fin 1) : q.y j ∈ S := by
      have e : j = 0 := Subsingleton.elim _ _
      subst j
      exact subset_closure ⟨(1 : Fin 7), rfl⟩
    have hxS (j : Fin 5) : x j ∈ S := by
      apply subset_closure
      exact ⟨j.natAdd 2, by simp [thirdLayerGenerators]⟩
    apply top_unique
    rw [← q.generators, closure_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · change q.z ∈ S
        exact hzS
      · have hk : k = 0 := Subsingleton.elim _ _
        subst k
        change q.y 0 ∈ S
        exact hyS 0
    · intro j
      have h := S.mul_mem (hxS j) (S.inv_mem (S.pow_mem (hyS 0) (rankFive_fold c j).val))
      change thirdLayerGenerators q.z q.y q.x (j.natAdd 2) ∈ S
      simpa [thirdLayerGenerators, x] using h
  let q' : ThirdLayerChart c' G :=
    { z := q.z
      y := q.y
      x := x
      central_z := q.central_z
      z_square := q.z_square
      lower_comm := q.lower_comm
      lower_square := q.lower_square
      action_eq := by
        intro i j
        have e : j = 0 := Subsingleton.elim _ _
        subst j
        have hcomm : Commute (q.y 0 ^ (rankFive_fold c i).val) (q.y 0) :=
          (Commute.refl _).pow_left _
        rw [show x i = q.x i * q.y 0 ^ (rankFive_fold c i).val by rfl,
          commutatorElement_mul_left_eq_conj_mul, hcomm.commutator_eq, q.action_eq]
        simp [c', rankFive_normalized_data]
      upper_square := by
        intro i
        by_cases hi : i = 0
        · subst i
          simpa [hx0, c', rankFive_normalized_data, rankFive_fold] using q.upper_square 0
        · change (q.x i * q.y 0 ^ (rankFive_fold c i).val) ^ 2 = _
          rw [((hpass hi).pow_right _).mul_pow, hsq, q.upper_square,
            single_lower_word_mul_bit q.z_square]
          simp [c', rankFive_normalized_data]
      upper_comm := by
        intro p hp
        let i := p.1.1
        let j := p.1.2
        have hij : i < j := hp
        have hj : j ≠ 0 := by
          intro h
          change i.val < j.val at hij
          have h0 : j.val = 0 := congrArg Fin.val h
          omega
        by_cases hi : i = 0
        · have hp' : p = firstPair j := Subtype.ext (Prod.ext hi rfl)
          have hfold : rankFive_fold c j = (c.coeff p).2 := by simp [rankFive_fold, hj, hp']
          have hcomm : Commute (q.x j) (q.z ^ (rankFive_fold c j).val) :=
            (show Commute (q.x j) q.z from mem_center_iff.mp q.central_z _).pow_right _
          have hconj : q.x j * q.z ^ (rankFive_fold c j).val * (q.x j)⁻¹ =
              q.z ^ (rankFive_fold c j).val := by
            rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
          have hOld : ⁅q.x 0, q.x j⁆ = thirdLayerWord q.z q.y (c.coeff p) := by
            have h := q.upper_comm p hp
            change ⁅q.x i, q.x j⁆ = _ at h
            rwa [hi] at h
          change ⁅x i, x j⁆ = thirdLayerWord q.z q.y (c'.coeff p)
          rw [hi, hx0, show x j = q.x j * q.y 0 ^ (rankFive_fold c j).val by rfl,
            commutatorElement_mul_right_eq_mul_conj, hcomm_word,
            mul_assoc ⁅q.x 0, q.x j⁆, mul_assoc ⁅q.x 0, q.x j⁆, hconj, hOld,
            single_lower_word_mul_bit q.z_square, hfold]
          simp [c', rankFive_normalized_data, show p.1.1 = 0 from hi,
            show (0 : Fin 5) ≠ p.1.2 from Ne.symm hj, CharTwo.add_self_eq_zero]
        · have h₁ : Commute (q.y 0 ^ (rankFive_fold c i).val) (q.x j) :=
            (hpass hj).symm.pow_left _
          have h₂ : Commute (q.y 0 ^ (rankFive_fold c i).val) (q.y 0 ^ (rankFive_fold c j).val) :=
            (Commute.refl _).pow_pow _ _
          have h₃ : Commute (q.x i) (q.y 0 ^ (rankFive_fold c j).val) :=
            (hpass hi).pow_right _
          change ⁅q.x i * q.y 0 ^ (rankFive_fold c i).val,
            q.x j * q.y 0 ^ (rankFive_fold c j).val⁆ = _
          rw [commutatorElement_mul_left_eq_conj_mul, (h₁.mul_right h₂).commutator_eq,
            commutatorElement_mul_right_eq_mul_conj, h₃.commutator_eq]
          simp [c', rankFive_normalized_data, hp.ne, hi, ← q.upper_comm p hp, i, j]
      generators := hgen }
  refine ⟨c', q', ⟨hr.1, ?_⟩, rfl, ?_⟩
  · intro p
    have h0 : p.1.1.1 ≠ 0 := fun h => by simpa [h] using p.property.2
    have he : c'.coeff p.val = c.coeff p.val := by
      simp only [c', rankFive_normalized_data, p.property.1.ne, h0, ite_false]
    obtain ⟨v, hv, hσ, hτ⟩ := hr.2 p
    exact ⟨v, by rwa [he], hσ, hτ⟩
  · intro j hj
    have hj0 : (0 : Fin 5) ≠ j := by
      intro h
      have h0 : 0 = j.val := congrArg Fin.val h
      omega
    simp [c', rankFive_normalized_data, hj0]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankFive_active_leading_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankFive_active_leading_bits

/-- info: 'Erdos1160.Higman.rankFive_normalize_active_commutators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankFive_normalize_active_commutators
