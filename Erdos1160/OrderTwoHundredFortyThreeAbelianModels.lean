module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Abelian groups and centers at order 243
-/

@[expose] public section

namespace Erdos1160

private abbrev AbelianProfile := Σ d : ℕ, Fin d → ℕ

private def order243AbelianProfile : Fin 7 → AbelianProfile :=
  ![⟨1, ![5]⟩, ⟨2, ![1, 4]⟩, ⟨2, ![2, 3]⟩, ⟨3, ![1, 1, 3]⟩,
    ⟨3, ![1, 2, 2]⟩, ⟨4, ![1, 1, 1, 2]⟩, ⟨5, ![1, 1, 1, 1, 1]⟩]

private abbrev AbelianProfileGroup (a : AbelianProfile) :=
  (i : Fin a.1) → Multiplicative (ZMod (3 ^ a.2 i))

private theorem exists_order243AbelianProfile (d : ℕ) (b : Fin d → ℕ)
    (hb : ∀ i, 1 ≤ b i) (hm : Monotone b) (hs : ∑ i, b i = 5) (hd : d ≤ 5) :
    ∃ i, (⟨d, b⟩ : AbelianProfile) = order243AbelianProfile i := by
  interval_cases d
  · simp at hs
  · have h0 : b (0 : Fin 1) = 5 := by simpa using hs
    refine ⟨0, congrArg (Sigma.mk 1) ?_⟩
    funext i
    fin_cases i
    exact h0
  · have hsum : b 0 + b 1 = 5 := by simpa only [Fin.sum_univ_two] using hs
    have h01 := hm (show (0 : Fin 2) ≤ 1 by decide)
    have h0 := hb 0
    obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ : (b 0 = 1 ∧ b 1 = 4) ∨ (b 0 = 2 ∧ b 1 = 3) := by
      omega
    · refine ⟨1, congrArg (Sigma.mk 2) ?_⟩
      funext i
      fin_cases i <;> assumption
    · refine ⟨2, congrArg (Sigma.mk 2) ?_⟩
      funext i
      fin_cases i <;> assumption
  · have hsum : b 0 + b 1 + b 2 = 5 := by
      rw [Fin.sum_univ_three] at hs
      omega
    have h01 := hm (show (0 : Fin 3) ≤ 1 by decide)
    have h12 := hm (show (1 : Fin 3) ≤ 2 by decide)
    have h0 := hb 0
    obtain ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ :
        (b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 3) ∨ (b 0 = 1 ∧ b 1 = 2 ∧ b 2 = 2) := by
      omega
    · refine ⟨3, congrArg (Sigma.mk 3) ?_⟩
      funext i
      fin_cases i <;> assumption
    · refine ⟨4, congrArg (Sigma.mk 3) ?_⟩
      funext i
      fin_cases i <;> assumption
  · rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hs
    change b 0 + (b 1 + b 2 + b 3) = 5 at hs
    have h01 := hm (show (0 : Fin 4) ≤ 1 by decide)
    have h12 := hm (show (1 : Fin 4) ≤ 2 by decide)
    have h23 := hm (show (2 : Fin 4) ≤ 3 by decide)
    have h0 := hb 0
    obtain ⟨h0, h1, h2, h3⟩ : b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 1 ∧ b 3 = 2 := by
      omega
    refine ⟨5, congrArg (Sigma.mk 4) ?_⟩
    funext i
    fin_cases i <;> assumption
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three] at hs
    change b 0 + (b 1 + (b 2 + b 3 + b 4)) = 5 at hs
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    have h4 := hb 4
    obtain ⟨h0, h1, h2, h3, h4⟩ : b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 1 ∧ b 3 = 1 ∧ b 4 = 1 := by
      omega
    refine ⟨6, congrArg (Sigma.mk 5) ?_⟩
    funext i
    fin_cases i <;> assumption

private noncomputable def order243AbelianModel (i : Fin 7) : FiniteGrp.{0} :=
  FiniteGrp.of (AbelianProfileGroup (order243AbelianProfile i))

private theorem exists_order243AbelianModel (G : FiniteGrp.{0})
    (hG : Nat.card G = 243) (hab : IsAbelian G) :
    ∃ i, Nonempty (G ≃* order243AbelianModel i) := by
  classical
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
  obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hprod : ∏ i, f i = 3 ^ 5 := by
    rw [show 3 ^ 5 = 243 from rfl, ← hG, Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (f i) := ⟨by have := hf i; omega⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpow : ∀ i, ∃ a ≤ 5, f i = 3 ^ a := fun i =>
    (Nat.dvd_prime_pow Nat.prime_three).1 (hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  choose a _ hfa using hpow
  have ha (i : ι) : 1 ≤ a i := by
    by_contra! hi
    have hz : a i = 0 := by omega
    have h := hf i
    rw [hfa i, hz, pow_zero] at h
    omega
  have hs : ∑ i, a i = 5 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    change 3 ^ (∑ i, a i) = 3 ^ 5
    rw [← Finset.prod_pow_eq_pow_sum]
    simpa only [← hfa] using hprod
  have hd : Fintype.card ι ≤ 5 := by
    rw [← hs, ← Finset.card_univ]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => ha i)
  let σ := Fintype.equivFin ι
  let b (j : Fin (Fintype.card ι)) := a (σ.symm j)
  let τ := σ.trans (Tuple.sort b).symm
  let c := b ∘ Tuple.sort b
  have hc (i : ι) : a i = c (τ i) := by simp [c, τ, b]
  have hcs : ∑ j, c j = 5 := (Fintype.sum_equiv τ a c hc).symm.trans hs
  have hcp (j : Fin (Fintype.card ι)) : 1 ≤ c j := ha (τ.symm j)
  have hcm : Monotone c := Tuple.monotone_sort b
  obtain ⟨i, hi⟩ := exists_order243AbelianProfile _ c hcp hcm hcs hd
  let reindex : ((j : ι) → Multiplicative (ZMod (f j))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (τ.symm j)))) :=
    { Equiv.piCongrLeft' (fun j => Multiplicative (ZMod (f j))) τ with
      map_mul' := fun _ _ => rfl }
  let recast : ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (τ.symm j)))) ≃*
      AbelianProfileGroup ⟨Fintype.card ι, c⟩ :=
    MulEquiv.piCongrRight fun j =>
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hfa (τ.symm j))).toAddEquiv
  have he : Nonempty (G ≃* AbelianProfileGroup ⟨Fintype.card ι, c⟩) :=
    ⟨e.trans (reindex.trans recast)⟩
  rw [hi] at he
  exact ⟨i, he⟩

/-- The seven partitions of five bound the number of abelian groups of order 243. -/
theorem gWith_abelian_order_two_hundred_forty_three_le : gWith IsAbelian 243 ≤ 7 := by
  have hcover : classesWith IsAbelian 243 ⊆ Set.range (cls ∘ order243AbelianModel) := by
    rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
    obtain ⟨i, he⟩ := exists_order243AbelianModel G hG hab
    exact ⟨i, ((cls_eq_iff G _).mpr he).symm⟩
  calc
    _ ≤ (Set.range (cls ∘ order243AbelianModel)).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (Fin 7) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 7 := Nat.card_fin _

/-- A nonabelian group of order 243 has center of order at most 27. -/
theorem card_center_le_twenty_seven_of_nonabelian_order243 {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 243) (hnc : ¬ IsMulCommutative G) : Nat.card (Subgroup.center G) ≤ 27 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, _, hk⟩ := IsPGroup.card_center_eq_prime_pow
    (p := 3) (n := 5) hG (by decide)
  have hk3 : k ≤ 3 := by
    by_contra! h
    have hcyclic : IsCyclic (G ⧸ Subgroup.center G) := by
      apply isCyclic_of_card_dvd_prime (p := 3)
      rw [← mul_dvd_mul_iff_left (show (81 : ℕ) ≠ 0 by decide),
        show (81 : ℕ) * 3 = 243 by decide, ← hG, ← (Subgroup.center G).card_mul_index]
      apply mul_dvd_mul_right
      rw [hk]
      exact Nat.pow_dvd_pow 3 (show 4 ≤ k by omega)
    exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G)
  rw [hk]
  exact Nat.pow_le_pow_right (by decide) hk3

end Erdos1160

/-- info: 'Erdos1160.gWith_abelian_order_two_hundred_forty_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelian_order_two_hundred_forty_three_le

/-- info: 'Erdos1160.card_center_le_twenty_seven_of_nonabelian_order243' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_center_le_twenty_seven_of_nonabelian_order243
