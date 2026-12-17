module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Abelian groups of order eighty-one

The cyclic factors of an abelian group of order eighty-one have orders that are
powers of three. Their exponents partition four, which gives five models.
-/

@[expose] public section

namespace Erdos1160

private abbrev CyclicFactors {d : ℕ} (m : Fin d → ℕ) :=
  (i : Fin d) → Multiplicative (ZMod (m i))

private def castZMod {n m : ℕ} (h : n = m) :
    Multiplicative (ZMod n) ≃* Multiplicative (ZMod m) :=
  AddEquiv.toMultiplicative (ZMod.ringEquivCongr h).toAddEquiv

private def reindex_cyclic_factors {d : ℕ} {m n : Fin d → ℕ}
    (σ : Equiv.Perm (Fin d)) (h : ∀ i, m (σ.symm i) = n i) :
    CyclicFactors m ≃* CyclicFactors n :=
  let e : CyclicFactors m ≃* CyclicFactors (m ∘ σ.symm) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (m i))) σ with
      map_mul' := fun _ _ => rfl }
  e.trans (MulEquiv.piCongrRight fun i => castZMod (h i))

private theorem product_order_eighty_one (d : ℕ) (b : Fin d → ℕ)
    (hb : ∀ i, 1 ≤ b i) (hs : ∑ i, b i = 4) (hd : d ≤ 4) :
    let P := CyclicFactors (fun i => 3 ^ b i)
    Nonempty (P ≃* CyclicFactors ![81]) ∨
      Nonempty (P ≃* CyclicFactors ![27, 3]) ∨
      Nonempty (P ≃* CyclicFactors ![9, 9]) ∨
      Nonempty (P ≃* CyclicFactors ![9, 3, 3]) ∨
      Nonempty (P ≃* CyclicFactors (fun _ : Fin 4 => 3)) := by
  dsimp only
  interval_cases d
  · simp at hs
  · left
    have h0 : b (0 : Fin 1) = 4 := by simpa using hs
    refine ⟨reindex_cyclic_factors (Equiv.refl _) ?_⟩
    intro i
    fin_cases i
    simp [h0]
  · have hsum : b 0 + b 1 = 4 := by simpa only [Fin.sum_univ_two] using hs
    have h0 := hb 0
    have h1 := hb 1
    have hcases : (b 0 = 3 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 3) ∨
        (b 0 = 2 ∧ b 1 = 2) := by omega
    right
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      refine ⟨reindex_cyclic_factors (Equiv.refl _) ?_⟩
      intro i
      fin_cases i <;> simp [h0, h1]
    · left
      refine ⟨reindex_cyclic_factors (Equiv.swap 0 1) ?_⟩
      intro i
      fin_cases i <;> simp [h0, h1]
    · right
      left
      refine ⟨reindex_cyclic_factors (Equiv.refl _) ?_⟩
      intro i
      fin_cases i <;> simp [h0, h1]
  · right
    right
    right
    left
    have hsum : b 0 + b 1 + b 2 = 4 := by simpa only [Fin.sum_univ_three] using hs
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have hcases : (b 0 = 2 ∧ b 1 = 1 ∧ b 2 = 1) ∨
        (b 0 = 1 ∧ b 1 = 2 ∧ b 2 = 1) ∨ (b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 2) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨reindex_cyclic_factors (Equiv.refl _) ?_⟩
      intro i
      fin_cases i <;> simp [h0, h1, h2]
    · refine ⟨reindex_cyclic_factors (Equiv.swap 0 1) ?_⟩
      intro i
      fin_cases i <;> simp [Equiv.swap_apply_def, h0, h1, h2]
    · refine ⟨reindex_cyclic_factors (Equiv.swap 0 2) ?_⟩
      intro i
      fin_cases i <;> simp [Equiv.swap_apply_def, h0, h1, h2]
  · right
    right
    right
    right
    have hsum : b 0 + b 1 + b 2 + b 3 = 4 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_three] at hs
      change b 0 + (b 1 + b 2 + b 3) = 4 at hs
      omega
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    have hb1 (i : Fin 4) : b i = 1 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
        fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl | rfl <;> omega
    refine ⟨MulEquiv.piCongrRight fun i => castZMod ?_⟩
    change 3 ^ b i = 3
    rw [hb1 i, pow_one]

/-- The five partitions of four give the cyclic factors of every abelian group of order 81. -/
theorem exists_orderEightyOne_abelian_product (G : Type) [CommGroup G] [Finite G]
    (hG : Nat.card G = 81) :
    Nonempty (G ≃* ((i : Fin 1) → Multiplicative (ZMod ((![81] : Fin 1 → ℕ) i)))) ∨
    Nonempty (G ≃* ((i : Fin 2) → Multiplicative (ZMod ((![27, 3] : Fin 2 → ℕ) i)))) ∨
    Nonempty (G ≃* ((i : Fin 2) → Multiplicative (ZMod ((![9, 9] : Fin 2 → ℕ) i)))) ∨
    Nonempty (G ≃* ((i : Fin 3) → Multiplicative (ZMod ((![9, 3, 3] : Fin 3 → ℕ) i)))) ∨
    Nonempty (G ≃* ((i : Fin 4) → Multiplicative (ZMod ((fun _ : Fin 4 => (3 : ℕ)) i)))) := by
  classical
  obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hprod : ∏ i, f i = 3 ^ 4 := by
    rw [show 3 ^ 4 = 81 from rfl, ← hG, Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (f i) := ⟨by have := hf i; omega⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpow : ∀ i, ∃ a ≤ 4, f i = 3 ^ a := fun i =>
    (Nat.dvd_prime_pow Nat.prime_three).1 (hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  choose a _ hfa using hpow
  have ha (i : ι) : 1 ≤ a i := by
    by_contra! hi
    have hz : a i = 0 := by omega
    have h := hf i
    rw [hfa i, hz, pow_zero] at h
    omega
  have hs : ∑ i, a i = 4 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    change 3 ^ (∑ i, a i) = 3 ^ 4
    rw [← Finset.prod_pow_eq_pow_sum]
    simpa only [← hfa] using hprod
  have hd : Fintype.card ι ≤ 4 := by
    rw [← hs, ← Finset.card_univ]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => ha i)
  let σ := Fintype.equivFin ι
  let b (j : Fin (Fintype.card ι)) := a (σ.symm j)
  have hbs : ∑ j, b j = 4 :=
    (Fintype.sum_equiv σ a b (by intro i; simp [b])).symm.trans hs
  let reindex : ((i : ι) → Multiplicative (ZMod (f i))) ≃*
      CyclicFactors (fun j => f (σ.symm j)) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (f i))) σ with
      map_mul' := fun _ _ => rfl }
  let recast : CyclicFactors (fun j => f (σ.symm j)) ≃*
      CyclicFactors (fun j => 3 ^ b j) :=
    MulEquiv.piCongrRight fun j => castZMod (hfa (σ.symm j))
  let e' := e.trans (reindex.trans recast)
  rcases product_order_eighty_one _ b (fun i => ha (σ.symm i)) hbs hd with
    hC | hD | hE | hF | hH
  · obtain ⟨eC⟩ := hC
    exact Or.inl ⟨e'.trans eC⟩
  · obtain ⟨eD⟩ := hD
    exact Or.inr (Or.inl ⟨e'.trans eD⟩)
  · obtain ⟨eE⟩ := hE
    exact Or.inr (Or.inr (Or.inl ⟨e'.trans eE⟩))
  · obtain ⟨eF⟩ := hF
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e'.trans eF⟩)))
  · obtain ⟨eH⟩ := hH
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e'.trans eH⟩)))

/--
info: 'Erdos1160.exists_orderEightyOne_abelian_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_orderEightyOne_abelian_product

end Erdos1160
