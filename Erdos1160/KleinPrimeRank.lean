module

public import Erdos1160.KleinParity
public import Erdos1160.KleinRank
public import Erdos1160.Order1040SylowFixedPoints
public import Erdos1160.PrimeFixedDegree
import Mathlib.Tactic.Ring

/-!
# Odd degrees and odd prime subgroups normalized by involutions

An involution either centralizes the prime subgroup or inverts it.
In the first case it lies in a conjugate of the odd complement.
In the second case the nonidentity terms in a character sum pair off,
so a representation of odd degree has a nonzero fixed vector.
-/

@[expose] public section

open Subgroup Finset Erdos1160.CharacterRows

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] {P : Sylow 2 G} {t : G}
variable {K : Subgroup G} {h : ℕ}

private theorem rank_positive_of_inverts {z : G} (R : Subgroup G) [Fintype R]
    (ho : ¬ 2 ∣ Nat.card R) (hi : InvertsSubgroup z R)
    (χ : Irr G) (hd : ¬ 2 ∣ χ.degreeNat) : 0 < fixedRank χ R.subtype := by
  classical
  by_contra! he
  have hs := fixedRank_sum χ R.subtype
  rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_eq_zero] at hs
  have hz := hs.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
  let F (x : R) := χ x.val - χ 1
  have hu : ∑ x, F x = (Nat.card R : ℂ) * ((-(χ.degreeNat : ℤ) : ℤ) : ℂ) := by
    unfold F
    rw [sum_sub_distrib, show ∑ x : R, χ x.val = 0 from hz, sum_const, card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, Irr.degreeNat_spec]
    push_cast
    ring
  have hh : (2 : ℤ) ∣ -(χ.degreeNat : ℤ) := by
    refine even_average F (fun x => (χ.isIntegral_apply _).sub (χ.isIntegral_apply 1))
      ?_ ?_ ho hu
    · intro x
      have hc : IsConj x.val (x⁻¹).val := isConj_iff.mpr ⟨z, hi _ x.property⟩
      exact congrArg (fun w : ℂ => w - χ 1) (χ.toClassFunction.apply_eq_of_isConj hc.symm)
    · intro x hx
      have h₂ : x ^ 2 = 1 := by rw [pow_two, ← inv_eq_iff_mul_eq_one]; exact hx
      have hx' : x = 1 := by
        by_contra hn
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact ho ((orderOf_eq_prime h₂ hn) ▸ orderOf_dvd_natCard x)
      rw [hx', show F 1 = 0 from sub_self _, zero_div]
      exact isIntegral_zero
  exact hd (by exact_mod_cast dvd_neg.mp hh)

theorem Section.prime_rank (S : Section P t K h)
    (R : Subgroup G) [Fintype R] (hp : (Nat.card R).Prime) (ho : ¬ 2 ∣ Nat.card R)
    {z : G} (hz : orderOf z = 2) (hN : z ∈ normalizer (R : Set G))
    (χ : Irr G) (hd : ¬ 2 ∣ χ.degreeNat) (hk : 0 < fixedRank χ K.subtype) :
    0 < fixedRank χ R.subtype := by
  let : Fact (Nat.card R).Prime := ⟨hp⟩
  have hz₂ : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
  rcases involution_centralizes_or_inverts_prime_subgroup R rfl hz₂ hN with hc | hi
  · obtain ⟨g, hg⟩ := isConj_iff.mp (S.fusion z t hz S.order)
    change MulAut.conj g z = t at hg
    let φ : R →* G := (MulAut.conj g).toMonoidHom.comp R.subtype
    have hφ (x : R) : φ x ∈ K := by
      change MulAut.conj g x.val ∈ K
      rw [S.complement, (MulAut.conj g).orderOf_eq, mem_centralizer_singleton_iff,
        ← hg, ← map_mul, ← map_mul, mem_centralizer_iff.mp hc x.val x.property]
      exact ⟨rfl, fun hd => ho (hd.trans (R.orderOf_dvd_natCard x.property))⟩
    have he : fixedRank χ φ = fixedRank χ R.subtype := by
      have hχ (x : R) : χ (φ x) = χ (R.subtype x) :=
        χ.toClassFunction.apply_eq_of_isConj (isConj_iff.mpr ⟨g, rfl⟩).symm
      have h := fixedRank_sum χ φ
      simp_rw [hχ] at h
      exact_mod_cast h.symm.trans (fixedRank_sum χ R.subtype)
    rw [← he]
    exact hk.trans_le (fixedRank_mono _ _ _ (fun x => ⟨⟨_, hφ x⟩, rfl⟩))
  · exact rank_positive_of_inverts R ho hi χ hd

end Erdos1160.Klein
