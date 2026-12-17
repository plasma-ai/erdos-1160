module

public import Erdos1160.Order3120CharacterMoments

/-!
# Degree congruence for the two fusion classes at order 3120
-/

@[expose] public section

open Finset

namespace Erdos1160.Order3120

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem row_mod_four : ∀ (d : Fin 56) (b c : Fin 10),
    2 ≤ d.val → d.val ∣ 3120 → 6 * (b.val + c.val) ≤ d.val →
    let a : ℤ := (d.val : ℤ) - 6 * (b.val + c.val)
    let r : ℤ := 2 * a - b.val - c.val
    let s : ℤ := (b.val : ℤ) - c.val
    r ^ 2 ≤ 26 → s ^ 2 ≤ 2 → (4 : ℤ) ∣ (d.val : ℤ) * (r - s) := by decide +kernel

/-- The nontrivial irreducible rows have degree times the difference of the two
weights divisible by four. The trivial row contributes two to the same sum. -/
theorem false_of_sixfold_fusion {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 3120) (x : G) (hx : orderOf x = 13)
    (hcent : ∀ a : ZMod 13, a ≠ 0 → Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 13)
    (hfusion : ∀ a b : ZMod 13, a ≠ 0 → b ≠ 0 → (IsConj (x ^ a.val) (x ^ b.val) ↔ a ^ 6 = b ^ 6)) :
    False := by
  classical
  obtain ⟨a, b, c, hdegree, hvalue, hrn, hsn, hrw, hsw⟩ := character_rows x hx hcent hfusion
  let T : Irr G := Irr.one
  let r (χ : Irr G) : ℤ := 2 * (a χ : ℤ) - b χ - c χ
  let s (χ : Irr G) : ℤ := (b χ : ℤ) - c χ
  let W (χ : Irr G) : ℤ := (χ.degreeNat : ℤ) * (r χ - s χ)
  have hone : T.degreeNat = 1 := by
    have he : (T.degreeNat : ℂ) = 1 := by rw [← T.degreeNat_spec]; exact Irr.one_apply _
    exact_mod_cast he
  have htriv : W T = 2 := by
    obtain ⟨ha, hb⟩ : a T = 1 ∧ b T = 0 := by
      have h := hdegree T
      omega
    simp [W, r, s, hone, ha, hb]
  have hds : (∑ χ : Irr G, χ.degreeNat ^ 2) = 3120 := by
    have h := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec, hG] at h
    exact_mod_cast h
  have hdiv (χ : Irr G) (hχ : χ ≠ T) : (4 : ℤ) ∣ W χ := by
    have hmin : 2 ≤ χ.degreeNat := by
      by_contra! h
      have hp := χ.degreeNat_pos
      have hd : χ.degreeNat = 1 := by omega
      have he := hdegree χ
      obtain ⟨ha, hb, hc⟩ : a χ = 1 ∧ b χ = 0 ∧ c χ = 0 := by omega
      have hmem : x ∈ χ.ker := by
        apply (Irr.mem_ker_iff χ x).mpr
        rw [hvalue χ hb hc, ha, χ.degreeNat_spec, hd]
      rcases Subgroup.Normal.eq_bot_or_eq_top χ.ker with hk | hk
      · rw [hk, Subgroup.mem_bot] at hmem
        simp [hmem] at hx
      · exact hχ (Irr.eq_one_of_ker_eq_top χ hk)
    have hd : χ.degreeNat ∣ 3120 := by
      obtain ⟨n, he, hn⟩ := Irr.exists_degree_dvd_card χ
      have heq : χ.degreeNat = n := by exact_mod_cast χ.degreeNat_spec.symm.trans he
      rwa [heq, ← hG]
    have hmax : χ.degreeNat < 56 := by
      have hh := single_le_sum (f := fun η : Irr G => η.degreeNat ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ χ)
      rw [hds] at hh
      by_contra! hn
      have hmul := Nat.pow_le_pow_left hn 2
      omega
    have hdeg := hdegree χ
    have hb : b χ < 10 := by omega
    have hc : c χ < 10 := by omega
    have hr : r χ ^ 2 ≤ 26 := by
      change ∑ η, r η ^ 2 = 26 at hrn
      exact (single_le_sum (f := fun η : Irr G => r η ^ 2) (fun _ _ => sq_nonneg _) (mem_univ χ)).trans_eq hrn
    have hs : s χ ^ 2 ≤ 2 := by
      change ∑ η, s η ^ 2 = 2 at hsn
      exact (single_le_sum (f := fun η : Irr G => s η ^ 2) (fun _ _ => sq_nonneg _) (mem_univ χ)).trans_eq hsn
    have ha : (χ.degreeNat : ℤ) - 6 * ((b χ : ℤ) + c χ) = a χ := by omega
    have hle : 6 * (b χ + c χ) ≤ χ.degreeNat := by omega
    have h := row_mod_four ⟨χ.degreeNat, hmax⟩ ⟨b χ, hb⟩ ⟨c χ, hc⟩ hmin hd hle
    dsimp only at h
    rw [ha] at h
    exact h hr hs
  have hsum : ∑ χ, W χ = 0 := by
    change (∑ χ, (χ.degreeNat : ℤ) * r χ) = 0 at hrw
    change (∑ χ, (χ.degreeNat : ℤ) * s χ) = 0 at hsw
    simp only [W, mul_sub, sum_sub_distrib, hrw, hsw, sub_zero]
  rw [Fintype.sum_eq_add_sum_subtype_ne W T, htriv] at hsum
  have hh : (4 : ℤ) ∣ ∑ χ : {χ : Irr G // χ ≠ T}, W χ.val :=
    Finset.dvd_sum fun χ _ => hdiv χ.val χ.property
  omega

end Erdos1160.Order3120
