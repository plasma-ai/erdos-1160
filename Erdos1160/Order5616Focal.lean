module

public import Erdos1160.Order5616SylowFusion
import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.Nilpotent

/-! # A small index from a self-normalizing Sylow three-subgroup at order 5616 -/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Order5616

local instance order5616FocalPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem small_index_of_two_hundred_eight {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hns : ¬ Group.IsSolvable G) (hs : Nat.card (Sylow 3 G) = 208) :
    SmallIndex G := by
  classical
  by_contra hno
  let P : Sylow 3 G := default
  have hp : Nat.card P = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 208) hG (by decide)).1
  have hn : normalizer (P : Set G) = P.toSubgroup := by
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hs, hG] at h
    have hncard : Nat.card (normalizer (P : Set G)) = 27 := by omega
    exact (eq_of_le_of_card_ge P.le_normalizer (hncard.trans hp.symm).le).symm
  have hfoc : focalSubgroup P.toSubgroup ≤ (commutator P).map P.toSubgroup.subtype := by
    rw [focalSubgroup_def]
    rw [Subgroup.closure_le]
    rintro _ ⟨hmem, x, hx, u, rfl⟩
    let y := u * x * u⁻¹
    have hy : y ∈ P := by
      have h := P.toSubgroup.mul_mem (P.toSubgroup.inv_mem hmem) hx
      have hh : y = ⁅x, u⁆⁻¹ * x := by dsimp [y]; rw [commutatorElement_def]; group
      rwa [hh]
    have hy' : y ∈ u • P := ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hP⟩ := centralizer_transitive hG hno y (u • P) P hy' hy
    have hcu : c * u ∈ P.toSubgroup := by
      rw [← hn]
      exact Sylow.smul_eq_iff_mem_normalizer.mp (by rwa [mul_smul])
    let a : P := ⟨x, hx⟩
    let b : P := ⟨c * u, hcu⟩
    have hcb : (c * u) * x * (c * u)⁻¹ = y := by
      calc
        _ = c * y * c⁻¹ := by dsimp [y]; group
        _ = y := by rw [mem_centralizer_singleton_iff.mp hc]; group
    refine ⟨⁅a, b⁆, commutator_mem_commutator (mem_top _) (mem_top _), ?_⟩
    change ⁅x, c * u⁆ = ⁅x, u⁆
    calc
      _ = x * ((c * u) * x * (c * u)⁻¹)⁻¹ := by rw [commutatorElement_def]; group
      _ = x * y⁻¹ := by rw [hcb]
      _ = ⁅x, u⁆ := by rw [commutatorElement_def]; dsimp [y]; group
  have hperfect : commutator G = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · exact (hns ⟨1, (derivedSeries_one G).trans h⟩).elim
    · exact h
  have hF := Subgroup.commutator_inf_eq_focalSubgroup P
  rw [hperfect, top_inf_eq] at hF
  have hpcom : P.toSubgroup ≤ (commutator P).map P.toSubgroup.subtype := hF.le.trans hfoc
  have he : commutator P = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, ha, he⟩ := hpcom x.property
    exact P.toSubgroup.subtype_injective he ▸ ha
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hp]; decide)
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial P).ne he

end Erdos1160.Order5616
