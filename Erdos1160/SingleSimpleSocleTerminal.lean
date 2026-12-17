module

public import Erdos1160.RadicalFreeProductSocleProfile
public import Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.SolvableNormalAbelian
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Finset

namespace Erdos1160

/-- When the order excludes two simple factors, the radical quotient lies between a
single simple socle and its automorphism group. -/
theorem exists_single_simple_radical_quotient_bounds {n : ℕ} {S : Finset ℕ} {A : ℕ → ℕ}
    (hclass : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H →
      Nat.card H ∣ n → Nat.card H ∈ S)
    (haut : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → Nat.card H ∈ S →
      Nat.card (MulAut H) ∣ A (Nat.card H))
    (hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ n)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
    ∃ s ∈ S, s ∣ Nat.card (G ⧸ solvableRadical G) ∧
      Nat.card (G ⧸ solvableRadical G) ∣ A s := by
  classical
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hdiv : Nat.card Q ∣ n := hG ▸ R.card_quotient_dvd_card
  have hnon : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hbot := quotient_solvableRadical_no_solvable_normal_subgroup G
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ :=
    exists_nonabelian_simple_socle_profile Q hbot
  have hs (i : Fin k) : s i ∈ S := by
    obtain ⟨hc, hi, hna⟩ := hF i
    let : IsSimpleGroup (F i) := hi
    have hns' : ¬ Group.IsSolvable (F i) := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    rw [← hc]
    exact hclass _ hi hns' (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hdiv))
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card Q ≠ 1) (hz.mp he)
    by_contra he
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hne : i ≠ j := fun hh => (by decide : 0 ≠ 1) (congrArg Fin.val hh)
    have hd := prod_dvd_prod_of_subset ({i, j} : Finset (Fin k)) univ s (subset_univ _)
    rw [prod_pair hne] at hd
    exact hpair _ (hs i) _ (hs j) (hd.trans (hprod.trans hdiv))
  subst k
  let eS := e.trans (MulEquiv.piUnique _)
  let f := (MulAut.congr eS).toMonoidHom.comp (MulAut.conjNormal (H := socle Q))
  have hf := (MulAut.congr eS).injective.comp (socle_conjugation_injective_of_radical_free hbot)
  have hm : Nat.card (F 0) ∈ S := (hF 0).1.symm ▸ hs 0
  refine ⟨Nat.card (F 0), hm, ?_, ?_⟩
  · rw [(hF 0).1]
    exact (dvd_prod_of_mem s (mem_univ 0)).trans hprod
  · exact (Subgroup.card_dvd_of_injective f hf).trans (haut _ (hF 0).2.1 hm)

/-- Charge each admissible radical quotient by its terminal count and chief-factor lifts. -/
theorem nonsolvable_le_sum_of_radical_quotient_cost {n fuel : ℕ} (hn : 0 < n)
    (D : Finset ℕ) (B : ℕ → ℕ)
    (hcov : ∀ G : FiniteGrp.{0}, Nat.card G = n → ¬ Group.IsSolvable G →
      Nat.card (G ⧸ solvableRadical G) ∈ D)
    (hB : ∀ d ∈ D, gWith (fun G => solvableRadical G = ⊥) d ≤ B d)
    (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤
      ∑ d ∈ D, B d * refinedRadicalChiefLiftMultiplier d fuel n := by
  have h := Higman.gWith_le_sum_of_order_cover (n := n) (P := fun G => ¬ Group.IsSolvable G)
    (fun i : D => HasSolvableRadicalQuotientOrder i.val)
    (fun G hG hns => ⟨⟨_, hcov G hG hns⟩, rfl⟩)
  rw [sum_coe_sort D (fun d => gWith (HasSolvableRadicalQuotientOrder d) n)] at h
  refine h.trans (sum_le_sum fun d hd => ?_)
  have h' := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
    d fuel n (refined_radical_chief_factor_bounds _) hn (hu d hd)
  rw [gWith_radical_quotient_order_self] at h'
  exact h'.trans (Nat.mul_le_mul_right _ (hB d hd))

end Erdos1160
