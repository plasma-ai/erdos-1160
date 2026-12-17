module

public import Erdos1160.SeedFourteenTwoSocleRows
import all Erdos1160.SeedFourteenTwoSocleCases
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.Order1680RadicalFree

/-! # Small simple factors in a nonsimple radical-free socle through order 32768 -/

public section

open Finset Subgroup Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

@[expose] def pairFactorOrders : Finset ℕ := {60,168,336,360,504}

theorem small_nonabelian_simple_factor (F : FiniteGrp.{0}) [IsSimpleGroup F]
    (hna : ¬ IsMulCommutative F) (hle : Nat.card F ≤ 546) : Nat.card F ∈ pairFactorOrders := by
  by_cases hs : Nat.card F ≤ 273
  · rcases small_simple_orders F hna hs with h | h <;> rw [h] <;> decide +kernel
  have test (m : ℕ) (hl : 274 ≤ m) (hu : m ≤ 546) : m ∈ pairFactorOrders ∨ extraExcluded m := by
    by_cases h0 : m < 313
    · have hc : ∀ j ∈ range 39, 274+j ∈ pairFactorOrders ∨ extraExcluded (274+j) := by decide +kernel
      have h := hc (m-274) (mem_range.mpr (by omega))
      rwa [show 274 + (m-274) = m by omega] at h
    by_cases h1 : m < 352
    · have hc : ∀ j ∈ range 39, 313+j ∈ pairFactorOrders ∨ extraExcluded (313+j) := by decide +kernel
      have h := hc (m-313) (mem_range.mpr (by omega))
      rwa [show 313 + (m-313) = m by omega] at h
    by_cases h2 : m < 391
    · have hc : ∀ j ∈ range 39, 352+j ∈ pairFactorOrders ∨ extraExcluded (352+j) := by decide +kernel
      have h := hc (m-352) (mem_range.mpr (by omega))
      rwa [show 352 + (m-352) = m by omega] at h
    by_cases h3 : m < 430
    · have hc : ∀ j ∈ range 39, 391+j ∈ pairFactorOrders ∨ extraExcluded (391+j) := by decide +kernel
      have h := hc (m-391) (mem_range.mpr (by omega))
      rwa [show 391 + (m-391) = m by omega] at h
    by_cases h4 : m < 469
    · have hc : ∀ j ∈ range 39, 430+j ∈ pairFactorOrders ∨ extraExcluded (430+j) := by decide +kernel
      have h := hc (m-430) (mem_range.mpr (by omega))
      rwa [show 430 + (m-430) = m by omega] at h
    by_cases h5 : m < 508
    · have hc : ∀ j ∈ range 39, 469+j ∈ pairFactorOrders ∨ extraExcluded (469+j) := by decide +kernel
      have h := hc (m-469) (mem_range.mpr (by omega))
      rwa [show 469 + (m-469) = m by omega] at h
    have hc : ∀ j ∈ range 39, 508+j ∈ pairFactorOrders ∨ extraExcluded (508+j) := by decide +kernel
    have h := hc (m-508) (mem_range.mpr (by omega))
    rwa [show 508 + (m-508) = m by omega] at h
  exact (test _ (by omega) hle).resolve_right
    (extraExcluded_false F (fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩))

abbrev FactorFamily (F : FiniteGrp.{0}) := IsSimpleGroup F ∧ ¬ IsMulCommutative F

@[expose] def pairTerminal (a b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  if a = 60 ∧ b = 60 then HasRadicalFreeSocleType TwoAlternatingFive G
  else HasProductSocleProfile FactorFamily ![a,b] G

theorem radical_free_socle_cases_to_32768 (G : FiniteGrp.{0}) (hr : solvableRadical G = ⊥)
    (hn : Nat.card G ≠ 1) (hle : Nat.card G ≤ 32768) :
    IsSimpleGroup (socle G) ∨ ∃ a ∈ pairFactorOrders, ∃ b ∈ pairFactorOrders,
      a*b ∣ Nat.card G ∧ pairTerminal a b G := by
  classical
  have hbot := order1680_no_solvable_normal_subgroup hr
  obtain ⟨k,s,hz,_,_,hp,F,hF,_,⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).2.1
  have hmin (i : Fin k) : 60 ≤ s i := by
    by_contra! h
    have hc := (hF i).1
    rcases small_simple_orders (F i) (hF i).2.2 (by omega) with h | h <;> omega
  have hbound : (∏ i, s i) ≤ 32768 := (Nat.le_of_dvd Nat.card_pos hp).trans hle
  have hk : k = 1 ∨ k = 2 := by
    have h0 : k ≠ 0 := fun he => hn (hz.mp he)
    have h := prod_le_prod (s := univ) (fun i _ => hmin i)
    simp only [prod_const,card_univ,Fintype.card_fin] at h
    by_contra! hh
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 60) (by omega : 3 ≤ k)
    omega
  rcases hk with rfl | rfl
  · exact Or.inl (e.trans (MulEquiv.piUnique _)).isSimpleGroup
  · rw [Fin.prod_univ_two] at hbound hp
    have h0 := Nat.mul_le_mul_right (s 1) (hmin 0)
    have h1 := Nat.mul_le_mul_left (s 0) (hmin 1)
    have hs (i : Fin 2) : s i ∈ pairFactorOrders := by
      rw [← (hF i).1]
      apply small_nonabelian_simple_factor _ (hF i).2.2
      rw [(hF i).1]
      fin_cases i
      · change s 0 ≤ 546
        omega
      · change s 1 ≤ 546
        omega
    refine Or.inr ⟨s 0,hs 0,s 1,hs 1,hp,?_⟩
    unfold pairTerminal
    split
    · rename_i h
      have hc (i : Fin 2) : Nat.card (F i) = 60 := by
        rw [(hF i).1]
        fin_cases i
        · exact h.1
        · exact h.2
      exact ⟨hbot,⟨e.trans (MulEquiv.piCongrRight fun i =>
        (mulEquiv_alternating_five_of_simple_sixty (hc i)).some)⟩⟩
    · have he : ![s 0,s 1] = s := by funext i; fin_cases i <;> rfl
      rw [he]
      exact ⟨F,hF,hbot,⟨e⟩⟩

end Erdos1160.SeedFifteen
