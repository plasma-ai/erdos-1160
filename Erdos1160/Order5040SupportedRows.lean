module

public import Erdos1160.Order5040CharacterColumns

@[expose] public section

open Finset

namespace Erdos1160.Order5040

/-- The nonprincipal rows with a nonzero seven-column entry, with their moments and
the obstruction from the omitted degree squares. -/
theorem exists_supported_rows {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 5040) (hns : ¬ Group.IsSolvable G) (x t : G)
    (hx : orderOf x = 7) (ht : orderOf t = 2)
    (hf : ∀ a : ZMod 7, a ≠ 0 → IsConj x (x ^ a.val))
    (hxC : Nat.card (Subgroup.centralizer ({x} : Set G)) = 7)
    (hpair : MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
      (ConjClasses.mk x) = 7) :
    let c := Nat.card (Subgroup.centralizer ({t} : Set G))
    ∃ R : Multiset (ℤ × ℕ × ℤ),
      (∀ r ∈ R, r.1 ≠ 0 ∧ 2 ≤ r.2.1 ∧ r.2.1 ≤ 70 ∧ r.2.1 ∣ 5040 ∧
        (7 : ℤ) ∣ (r.2.1 : ℤ) - r.1 ∧ (4 : ℤ) ∣ r.2.2 - (r.2.1 : ℤ) ∧
        r.2.2.natAbs < r.2.1) ∧
      (R.map (fun r => r.1.natAbs ^ 2)).sum = 6 ∧
      (R.map (fun r => r.1 * (r.2.1 : ℤ))).sum = -1 ∧
      1 + (R.map (fun r => r.2.1 ^ 2)).sum ≤ 5040 ∧
      (1 + (R.map (fun r => r.2.1 ^ 2)).sum) % 49 = 5040 % 49 ∧
      (R.map (fun r => r.1 * r.2.2)).sum = -1 ∧
      1 + (R.map (fun r => r.2.2.natAbs ^ 2)).sum ≤ c ∧
      (5040 : ℤ) + (R.map (fun r => r.1 * r.2.2 ^ 2 * ((5040 / r.2.1 : ℕ) : ℤ))).sum =
        7 * (c : ℤ) ^ 2 ∧
      (1 + (R.map (fun r => r.2.2.natAbs ^ 2)).sum = c →
        (1 + (R.map (fun r => r.2.1 ^ 2)).sum) % 16 ≠ 8) := by
  classical
  let c := Nat.card (Subgroup.centralizer ({t} : Set G))
  obtain ⟨w, b, hw₁, hb₁, hw₇, hb₄, hstrict, hdegree, hww, hdw, hwb, hbb, hco⟩ :=
    character_columns hG hns x t hx ht hf hxC hpair
  let T : Irr G := Irr.one
  let U := univ.erase T
  let A := U.filter fun χ => w χ ≠ 0
  let B := U.filter fun χ => ¬ w χ ≠ 0
  let row (χ : Irr G) : ℤ × ℕ × ℤ := (w χ, χ.degreeNat, b χ)
  have hsplit {M : Type} [AddCommMonoid M] (f : Irr G → M) :
      f T + (∑ χ ∈ A, f χ) + (∑ χ ∈ B, f χ) = ∑ χ, f χ := by
    rw [add_assoc, show (∑ χ ∈ A, f χ) + (∑ χ ∈ B, f χ) = ∑ χ ∈ U, f χ from
      sum_filter_add_sum_filter_not U (fun χ => w χ ≠ 0) f]
    exact add_sum_erase _ _ (mem_univ T)
  have hw0 (χ) (hχ : χ ∈ B) : w χ = 0 := by simpa [B] using (mem_filter.mp hχ).2
  have hdeg₁ : T.degreeNat = 1 := by
    have h := T.degreeNat_spec.symm.trans (Irr.one_apply _)
    exact_mod_cast h
  change w T = 1 at hw₁
  change b T = 1 at hb₁
  have hsumw (f : Irr G → ℤ) : w T * f T + (∑ χ ∈ A, w χ * f χ) = ∑ χ, w χ * f χ := by
    have h := hsplit (fun χ => w χ * f χ)
    have hz : (∑ χ ∈ B, w χ * f χ) = 0 := sum_eq_zero fun χ hχ => by rw [hw0 χ hχ, zero_mul]
    simpa only [hz, add_zero] using h
  have hds : ∑ χ : Irr G, χ.degreeNat ^ 2 = 5040 := by
    have h := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec, hG] at h
    exact_mod_cast h
  have hdsplit := (hsplit (fun χ => χ.degreeNat ^ 2)).trans hds
  rw [hdeg₁, one_pow] at hdsplit
  have h49 : 49 ∣ ∑ χ ∈ B, χ.degreeNat ^ 2 := by
    refine dvd_sum fun χ hχ => ?_
    have h := (hw₇ χ).symm
    rw [hw0 χ hχ, Int.modEq_iff_dvd, sub_zero] at h
    obtain ⟨j, hj⟩ := (show 7 ∣ χ.degreeNat by exact_mod_cast h)
    exact ⟨j ^ 2, by rw [hj]; ring⟩
  have hbn : ∑ χ, (b χ).natAbs ^ 2 = c := by
    exact_mod_cast (show ∑ χ, (((b χ).natAbs ^ 2 : ℕ) : ℤ) = (c : ℤ) by
      simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hbb)
  have hbsplit := (hsplit (fun χ => (b χ).natAbs ^ 2)).trans hbn
  rw [hb₁] at hbsplit
  change 1 + _ + _ = c at hbsplit
  refine ⟨A.val.map row, ?_⟩
  simp only [Multiset.map_map, Function.comp_def, row]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.mp hr
    have ha := mem_filter.mp (show χ ∈ A from hχ)
    have hn := (mem_erase.mp ha.1).1
    obtain ⟨hmin, hmax, hdiv⟩ := hdegree χ hn
    obtain ⟨hlo, hhi⟩ := hstrict χ hn
    exact ⟨ha.2, hmin, hmax, hdiv, Int.modEq_iff_dvd.mp (hw₇ χ).symm,
      Int.modEq_iff_dvd.mp (hb₄ χ), by change (b χ).natAbs < χ.degreeNat; omega⟩
  · have h := hsumw w
    rw [hw₁] at h
    simp only [← sq] at h
    have hsq : (∑ χ ∈ A, w χ ^ 2) = 6 := by omega
    exact_mod_cast (show ∑ χ ∈ A, (((w χ).natAbs ^ 2 : ℕ) : ℤ) = 6 by
      simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hsq)
  · have h := hsumw (fun χ => (χ.degreeNat : ℤ))
    rw [hw₁, hdeg₁] at h
    have hd : (∑ χ : Irr G, w χ * (χ.degreeNat : ℤ)) = 0 := by
      simpa only [mul_comm (w _) (↑(Irr.degreeNat _))] using hdw
    change ∑ χ ∈ A, w χ * (χ.degreeNat : ℤ) = -1
    norm_num at h
    omega
  · change 1 + (∑ χ ∈ A, χ.degreeNat ^ 2) ≤ 5040
    omega
  · change (1 + ∑ χ ∈ A, χ.degreeNat ^ 2) % 49 = 5040 % 49
    omega
  · have h := hsumw b
    rw [hw₁, hb₁] at h
    change ∑ χ ∈ A, w χ * b χ = -1
    omega
  · change 1 + (∑ χ ∈ A, (b χ).natAbs ^ 2) ≤ c
    omega
  · have h := hsumw (fun χ => b χ ^ 2 * ((5040 / χ.degreeNat : ℕ) : ℤ))
    simp only [hw₁, hb₁, hdeg₁, Nat.div_one, one_pow, one_mul, ← mul_assoc] at h
    exact h.trans hco
  · intro he
    change 1 + (∑ χ ∈ A, (b χ).natAbs ^ 2) = c at he
    have hz : (∑ χ ∈ B, (b χ).natAbs ^ 2) = 0 := by omega
    have h16 : 16 ∣ ∑ χ ∈ B, χ.degreeNat ^ 2 := by
      refine dvd_sum fun χ hχ => ?_
      have hle := single_le_sum (f := fun χ => (b χ).natAbs ^ 2) (fun _ _ => Nat.zero_le _) hχ
      have hzero : b χ = 0 := by
        have : (b χ).natAbs ^ 2 = 0 := by omega
        simpa using this
      have h := (hb₄ χ).symm
      rw [hzero, Int.modEq_iff_dvd, sub_zero] at h
      obtain ⟨j, hj⟩ := (show 4 ∣ χ.degreeNat by exact_mod_cast h)
      exact ⟨j ^ 2, by rw [hj]; ring⟩
    change (1 + ∑ χ ∈ A, χ.degreeNat ^ 2) % 16 ≠ 8
    omega

end Erdos1160.Order5040

/-- info: 'Erdos1160.Order5040.exists_supported_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order5040.exists_supported_rows
