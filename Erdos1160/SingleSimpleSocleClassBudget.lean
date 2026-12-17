module

public import Erdos1160.SingleSimpleSocleTerminal
public import Erdos1160.FixedSocleOuterCount
import all Erdos1160.PiSimpleOuterAutomorphismOrder
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1680RadicalFree

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- Simple nonabelian groups have trivial solvable radical. -/
theorem simple_nonabelian_le_radical_free (s : ℕ) :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤
      gWith (fun H => solvableRadical H = ⊥) s := by
  apply Higman.gWith_le_of_order_cover
  rintro H _ ⟨hs, hna⟩
  let : IsSimpleGroup H := hs
  let R := solvableRadical H
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal R).resolve_right
  intro ht
  let : Group.IsSolvable (⊤ : Subgroup H) := ht ▸ solvableRadical_isSolvable H
  have hsol := Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := H)).toMonoidHom)
    (Subgroup.topEquiv (G := H)).surjective
  exact hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsol⟩⟩

private def HasSimpleSocleOrder (s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ H : FiniteGrp.{0}, Nat.card H = s ∧ IsSimpleGroup H ∧ ¬ IsMulCommutative H ∧
    HasRadicalFreeSocleType H G

private theorem class_cost_of_single_simple_socle {s n a : ℕ}
    (hAut : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ a) :
    gWith (HasSimpleSocleOrder s) n ≤
      gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s * (a / s) ^ (n / s).primeFactorsList.length := by
  classical
  let A (H : FiniteGrp.{0}) := IsSimpleGroup H ∧ ¬ IsMulCommutative H
  let C := classesWith A s
  let : Finite C := classesWith_finite A s
  let : Fintype C := Fintype.ofFinite C
  have hr (c : C) : ∃ H : FiniteGrp.{0}, (Nat.card H = s ∧ A H) ∧ cls H = c.val := c.property
  let F (c : C) := (hr c).choose
  have hrow (c : C) : gWith (HasRadicalFreeSocleType (F c)) n ≤
      (a / s) ^ (n / s).primeFactorsList.length := by
    obtain ⟨⟨hc, hi, hna⟩, _⟩ := (hr c).choose_spec
    let : IsSimpleGroup (F c) := hi
    have hz : center (F c) = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
      (fun he => hna (center_eq_top_iff.mp he))
    have hA := hAut (F c) hi hna hc
    rw [card_mulAut_eq_card_outer_mul_card hz, hc] at hA
    have hout := (Nat.le_div_iff_mul_le (by rw [← hc]; exact Nat.card_pos)).mpr hA
    have h := gWith_radical_free_of_socle_le_outer_prime_factor_tuples (F c) n
    rw [hc] at h
    exact h.trans (Nat.pow_le_pow_left hout _)
  have hcover : gWith (HasSimpleSocleOrder s) n ≤ ∑ c : C, gWith (HasRadicalFreeSocleType (F c)) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G _ ⟨H, hc, hs, hna, hR, ⟨e⟩⟩
    let c : C := ⟨cls H, H, ⟨hc, hs, hna⟩, rfl⟩
    obtain ⟨w⟩ := (cls_eq_iff H (F c)).mp (hr c).choose_spec.2.symm
    exact ⟨c, hR, ⟨e.trans w⟩⟩
  calc
    _ ≤ _ := hcover
    _ ≤ ∑ _ : C, (a / s) ^ (n / s).primeFactorsList.length := sum_le_sum fun c _ => hrow c
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
      rfl

/-- If two socle factors cannot occur, sum over the single simple factor and
the generators of the subgroup of its outer automorphism group. -/
theorem radical_free_le_single_simple_socle_cost {n : ℕ} (hn : 1 < n) (S : Finset ℕ)
    (A C : ℕ → ℕ)
    (hclass : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H →
      Nat.card H ∣ n → Nat.card H ∈ S)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ n)
    (hAut : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H ∈ S →
      Nat.card (MulAut H) ≤ A (Nat.card H))
    (hcap : ∀ s ∈ S, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ C s) :
    gWith (fun G => solvableRadical G = ⊥) n ≤
      ∑ s ∈ S, C s * (A s / s) ^ (n / s).primeFactorsList.length := by
  classical
  have hcov : gWith (fun G => solvableRadical G = ⊥) n ≤ ∑ x : S, gWith (HasSimpleSocleOrder x.1) n := by
    apply Higman.gWith_le_sum_of_order_cover
    intro G hG hR
    have hb := order1680_no_solvable_normal_subgroup hR
    obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hb
    have hs (i : Fin k) : s i ∈ S := by
      obtain ⟨hc, hi, hna⟩ := hF i
      let : IsSimpleGroup (F i) := hi
      have hns : ¬ Group.IsSolvable (F i) := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
      rw [← hc]
      exact hclass _ hi hns (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hG ▸ hprod))
    have hk : k = 1 := by
      have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
      by_contra he
      let i : Fin k := ⟨0, by omega⟩
      let j : Fin k := ⟨1, by omega⟩
      have hne : i ≠ j := fun hh => (by decide : 0 ≠ 1) (congrArg Fin.val hh)
      have hd := prod_dvd_prod_of_subset ({i, j} : Finset (Fin k)) univ s (subset_univ _)
      rw [prod_pair hne] at hd
      exact hpair _ (hs i) _ (hs j) (hd.trans (hG ▸ hprod))
    subst k
    exact ⟨⟨s 0, hs 0⟩, F 0, (hF 0).1, (hF 0).2.1, (hF 0).2.2, hb, ⟨e.trans (MulEquiv.piUnique _)⟩⟩
  rw [sum_coe_sort S (fun s => gWith (HasSimpleSocleOrder s) n)] at hcov
  refine hcov.trans (sum_le_sum fun s hs => ?_)
  exact (class_cost_of_single_simple_socle (a := A s) (s := s) (fun H hi hn he => by
    simpa only [he] using hAut H hi hn (he ▸ hs))).trans
    (Nat.mul_le_mul_right _ (hcap _ hs))

end Erdos1160
