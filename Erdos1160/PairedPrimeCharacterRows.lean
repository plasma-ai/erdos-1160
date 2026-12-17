module

public import Erdos1160.External.Burnside.Burnside
public import Erdos1160.CharacterDegreeEdges

/-!
# Degree congruences from cyclic restriction
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Remove the trivial character and apply the degree obstruction to the remaining rows. -/
theorem DegreeEdgeObstruction.false_of_cyclic_restriction_rows {n p k : ℕ}
    (c : DegreeEdgeObstruction n p k) (hpk : p = 2 * k + 1)
    {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = n) (x : G) (hx : x ≠ 1)
    (m₀ : Irr G → ℕ) (m : Fin k → Irr G → ℕ)
    (hdegree : ∀ χ, χ.degreeNat = m₀ χ + 2 * ∑ i, m i χ)
    (hvalue : ∀ χ, (∀ i, m i χ = 0) → χ x = (m₀ χ : ℂ))
    (hnorm : ∀ i, ∑ χ, ((m₀ χ : ℤ) - m i χ) ^ 2 = 3)
    (hweight : ∀ i, ∑ χ, (χ.degreeNat : ℤ) * ((m₀ χ : ℤ) - m i χ) = 0) :
    False := by
  classical
  let T : Irr G := Irr.one
  let X := {χ : Irr G // χ ≠ T}
  let w (i : Fin k) (χ : Irr G) : ℤ := (m₀ χ : ℤ) - m i χ
  have hone : T.degreeNat = 1 := by
    have h : (T.degreeNat : ℂ) = 1 := by rw [← T.degreeNat_spec]; exact Irr.one_apply _
    exact_mod_cast h
  have hlinear (χ : Irr G) (hχ : χ.degreeNat = 1) : m₀ χ = 1 ∧ ∀ i, m i χ = 0 := by
    have h := hdegree χ
    have hs : ∑ i, m i χ = 0 := by omega
    refine ⟨by omega, fun i => ?_⟩
    have hi : m i χ ≤ ∑ j, m j χ :=
      single_le_sum (f := fun j : Fin k => m j χ) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hwone (i : Fin k) : w i T = 1 := by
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
      exact hx hmem
    · exact χ.property (Irr.eq_one_of_ker_eq_top χ.val hk)
  have hd (χ : X) : χ.val.degreeNat ∣ n := by
    obtain ⟨d, hχ, hd⟩ := Irr.exists_degree_dvd_card χ.val
    have he : χ.val.degreeNat = d := by exact_mod_cast χ.val.degreeNat_spec.symm.trans hχ
    rwa [he, ← hG]
  apply c.false_of_differences (fun χ : X => χ.val.degreeNat) hmin hd
    (fun i χ => w i χ.val)
  · intro i
    have h : ∑ χ, w i χ ^ 2 = 3 := hnorm i
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ => w i χ ^ 2) T, hwone] at h
    change ∑ χ : X, w i χ.val ^ 2 = 2
    linarith
  · intro i
    have h : ∑ χ, (χ.degreeNat : ℤ) * w i χ = 0 := hweight i
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun χ : Irr G => (χ.degreeNat : ℤ) * w i χ) T,
      hwone, hone] at h
    change ∑ χ : X, (χ.val.degreeNat : ℤ) * w i χ.val = -1
    norm_num at h
    linarith
  · intro χ
    have h : (χ.val.degreeNat : ℤ) = (m₀ χ.val : ℤ) + 2 * ∑ i, (m i χ.val : ℤ) := by
      exact_mod_cast hdegree χ.val
    refine ⟨(m₀ χ.val : ℤ), ?_⟩
    simp only [w, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hpk
    rw [hp]
    linear_combination h

end Erdos1160
