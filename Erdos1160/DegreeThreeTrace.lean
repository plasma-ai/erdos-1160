module

public import Erdos1160.KleinRank
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The trace of an element of order three in degree three

The determinant is one. The eigenvalues are cube roots of unity, so they
are either all equal or all distinct. A nonidentity element of a simple
nonabelian group cannot be scalar in a nonprincipal representation.
-/

@[expose] public section

open Module

namespace Erdos1160.CharacterRows

private theorem cube_trace {a b c : ℂ} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1)
    (h : a * (b * c) = 1) (hne : ‖a + (b + c)‖ ≠ 3) : a + (b + c) = 0 := by
  have hab : a ≠ b := by
    rintro rfl
    have he : a = c := by
      apply mul_left_cancel₀ (show a * a ≠ 0 by
        apply mul_ne_zero <;> intro he <;> rw [he] at ha <;> norm_num at ha)
      linear_combination ha - h
    apply hne
    rw [← he, show a + (a + a) = 3 * a by ring, norm_mul]
    have hu : ‖a‖ = 1 := by
      have hh : ‖a‖ ^ 3 = 1 := by rw [← norm_pow, ha, norm_one]
      have hpos : 0 < ‖a‖ ^ 2 + ‖a‖ + 1 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (show (‖a‖ - 1) * (‖a‖ ^ 2 + ‖a‖ + 1) = 0 by nlinarith)).resolve_right hpos.ne')
    norm_num [hu]
  have hn : a * b ≠ 0 := by
    rw [← mul_assoc] at h
    exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  apply mul_left_cancel₀ (mul_ne_zero hn (sub_ne_zero.mpr hab))
  rw [mul_zero]
  linear_combination b * ha - a * hb + (a - b) * h

private theorem trace_three {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : End ℂ V) (hd : finrank ℂ V = 3) (hA : A ^ 3 = 1) (hdet : A.det = 1)
    (hne : ‖LinearMap.trace ℂ V A‖ ≠ 3) : LinearMap.trace ℂ V A = 0 := by
  have hs := IsAlgClosed.splits A.charpoly
  have hc : A.charpoly.roots.card = 3 := by
    rw [← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree, hd]
  have hroot (z : ℂ) (hz : z ∈ A.charpoly.roots) : z ^ 3 = 1 := by
    have hv := (End.hasEigenvalue_iff_isRoot_charpoly A z).mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz)
    have hw := hv.pow 3
    rw [hA] at hw
    obtain ⟨v, hmem, hv⟩ := hw.exists_hasEigenvector
    have he := End.mem_eigenspace_iff.mp hmem
    exact smul_left_injective ℂ hv (he.symm.trans (one_smul ℂ v).symm)
  obtain ⟨a, b, c, he⟩ := Multiset.card_eq_three.mp hc
  rw [End.det_eq_prod_roots_charpoly_of_splits hs, he] at hdet
  rw [End.trace_eq_sum_roots_charpoly_of_splits hs, he] at hne ⊢
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hne ⊢
  apply cube_trace (hroot a (by rw [he]; simp)) (hroot b (by rw [he]; simp)) _ hne
  simpa only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] using hdet

theorem degree_three_trace {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (χ : Irr G) (hχ : χ ≠ Irr.one) (hd : χ.degreeNat = 3)
    (x : G) (hx : x ^ 3 = 1) (hne : x ≠ 1) : χ x = 0 := by
  let ρ := Klein.moduleRep χ
  let δ : G →* ℂ := LinearMap.det.comp ρ
  have hk : δ.ker = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal δ.ker).resolve_left fun hb => ?_
    apply hns
    apply Group.isSolvable_of_comm
    intro a b
    apply δ.ker_eq_bot_iff.mp hb
    rw [map_mul, map_mul, mul_comm]
  have hdet : (ρ x).det = 1 := show x ∈ δ.ker from hk ▸ Subgroup.mem_top _
  have hs : ρ x ^ 3 = 1 := by rw [← map_pow, hx, map_one]
  have hdim : finrank ℂ χ.exists_simple'.choose = 3 := by
    have hv := Klein.moduleRep_char χ 1
    rw [Representation.char_one, Irr.degreeNat_spec, hd] at hv
    exact_mod_cast hv
  have hn := nonprincipal_norm_ne_degree hns hχ hne
  rw [hd, ← Klein.moduleRep_char χ x] at hn
  rw [← Klein.moduleRep_char χ x]
  apply trace_three (ρ x) hdim hs hdet
  rw [Nat.cast_ofNat] at hn
  exact hn

end Erdos1160.CharacterRows
