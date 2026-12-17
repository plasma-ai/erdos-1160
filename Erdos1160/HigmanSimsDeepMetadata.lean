module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The ordered size, relative index, and breadth data of deeper Sims layers
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- A composition gives the sizes of the deeper layers in order. At each layer,
its relative index exponents form a composition of its size, and its breadth
lies between one and its size. The breadth is recorded with zero-based indexing. -/
abbrev SimsDeepMetadata (t : ℕ) :=
  Σ c : Composition t, (i : Fin c.length) → Composition (c.blocksFun i) × Fin (c.blocksFun i)

/-- Preserve the actual layer order, the ordered relative indices within every
layer, and the breadth of each layer when forming the metadata. -/
theorem exists_simsDeepMetadata_of_layers {l t : ℕ} (m : Fin l → ℕ)
    (hm : ∀ i, 0 < m i) (hsum : ∑ i, m i = t) (relativeIndices : ∀ i, Composition (m i))
    (breadth : Fin l → ℕ) (hbpos : ∀ i, 0 < breadth i) (hble : ∀ i, breadth i ≤ m i) :
    ∃ (p : SimsDeepMetadata t) (e : Fin l ≃ Fin p.1.length),
      (∀ i, p.1.blocksFun (e i) = m i) ∧
      (∀ i, (p.2 (e i)).1.blocks = (relativeIndices i).blocks) ∧
      ∀ i, (p.2 (e i)).2.val + 1 = breadth i := by
  let c : Composition t :=
    ⟨List.ofFn m, fun {a} ha => (List.forall_mem_ofFn_iff.mpr hm) a ha,
      (List.sum_ofFn (f := m)).trans hsum⟩
  have hlen : c.length = l := List.length_ofFn
  let e : Fin l ≃ Fin c.length := finCongr hlen.symm
  have hc (j : Fin c.length) : c.blocksFun j = m (e.symm j) := by
    change (List.ofFn m).get j = m (e.symm j)
    rw [List.get_ofFn]
    rfl
  let b (j : Fin c.length) : Fin (c.blocksFun j) := ⟨breadth (e.symm j) - 1, by
    rw [hc]
    have hpos := hbpos (e.symm j)
    have hle := hble (e.symm j)
    omega⟩
  let p : SimsDeepMetadata t :=
    ⟨c, fun j => ((relativeIndices (e.symm j)).cast (hc j).symm, b j)⟩
  refine ⟨p, e, ?_, ?_, ?_⟩
  · intro i
    simpa only [e.symm_apply_apply] using hc (e i)
  · intro i
    change (relativeIndices (e.symm (e i))).blocks = (relativeIndices i).blocks
    rw [e.symm_apply_apply]
  · intro i
    change breadth (e.symm (e i)) - 1 + 1 = breadth i
    rw [e.symm_apply_apply]
    exact Nat.sub_add_cancel (hbpos i)

private theorem card_simsDeepMetadata_fiber_le {t : ℕ} (c : Composition t) :
    Nat.card ((i : Fin c.length) → Composition (c.blocksFun i) × Fin (c.blocksFun i)) ≤
      2 ^ (2 * (t - c.length)) := by
  have hsum : (∑ i : Fin c.length, (c.blocksFun i - 1)) = t - c.length := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => c.one_le_blocksFun i), c.sum_blocksFun]
    simp
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i : Fin c.length, 2 ^ ((c.blocksFun i - 1) + (c.blocksFun i - 1)) := by
      apply Finset.prod_le_prod
      intro i _
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Composition (c.blocksFun i)),
        composition_card, Nat.card_fin, pow_add]
      apply Nat.mul_le_mul_left
      have h := Nat.lt_two_pow_self (n := c.blocksFun i - 1)
      have hpos := c.one_le_blocksFun i
      omega
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsum, two_mul]

/-- The deeper layer sizes, ordered relative indices, and breadths fit within
the `3t - 2` bits reserved for their metadata when the deeper layers are nonempty. -/
theorem card_simsDeepMetadata_le {t : ℕ} (ht : 0 < t) :
    Nat.card (SimsDeepMetadata t) ≤ 2 ^ (3 * t - 2) := by
  classical
  calc
    _ = ∑ c : Composition t,
        Nat.card ((i : Fin c.length) → Composition (c.blocksFun i) × Fin (c.blocksFun i)) :=
      Nat.card_sigma
    _ ≤ ∑ _c : Composition t, 2 ^ (2 * (t - 1)) := by
      apply Finset.sum_le_sum
      intro c _
      refine (card_simsDeepMetadata_fiber_le c).trans (Nat.pow_le_pow_right (by decide) ?_)
      have hc : 0 < c.length := c.length_pos_iff.mpr ht
      omega
    _ = 2 ^ (t - 1) * 2 ^ (2 * (t - 1)) := by simp [composition_card]
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsDeepMetadata_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsDeepMetadata_le
