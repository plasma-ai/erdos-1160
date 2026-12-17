module

public import Erdos1160.Order1512SevenCoordinates
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Movers of the marked point in the order-1512 action
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order1512SevenShift_pow_none (n : ℕ) :
    (order1512SevenShift ^ n) none = none := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, order1512SevenShift_none]

private theorem order1512SevenShift_pow_some (n : ℕ) (i : Fin 5) (z : ZMod 7) :
    (order1512SevenShift ^ n) (some (i, z)) = some (i, z + (n : ZMod 7)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, order1512SevenShift_some, Nat.cast_succ, add_assoc]

/-- A mover can be chosen so that the preimage of the marked point has second
coordinate zero. -/
theorem exists_order1512_normalized_mover (I N : Subgroup (Perm Order1512Points))
    (hN : N = I ⊓ MulAction.stabilizer (Perm Order1512Points) (none : Order1512Points))
    (htrans : ∀ x, ∃ t ∈ I, t none = x)
    (hshift : zpowers order1512SevenShift ≤ N) {a : Order1512Points} (ha : a ≠ none) :
    ∃ i : Fin 5, ∃ t ∈ I, t none = a ∧ t (some (i, 0)) = none := by
  obtain ⟨r, hr, hra⟩ := htrans a
  cases hpreimage : r.symm none with
  | none =>
      exact (ha (hra.symm.trans ((r.symm_apply_eq).mp hpreimage).symm)).elim
  | some p =>
      obtain ⟨i, z⟩ := p
      let u := order1512SevenShift ^ z.val
      have huN : u ∈ N := hshift (by
        dsimp only [u]
        rw [← zpow_natCast]
        exact zpow_mem_zpowers _ _)
      have huI : u ∈ I := by
        rw [hN] at huN
        exact (Subgroup.mem_inf.mp huN).1
      refine ⟨i, r * u, I.mul_mem hr huI, ?_, ?_⟩
      · rw [Perm.mul_apply, order1512SevenShift_pow_none, hra]
      · have hu : u (some (i, 0)) = some (i, z) := by
          rw [order1512SevenShift_pow_some, zero_add, ZMod.natCast_zmod_val]
        rw [Perm.mul_apply, hu, ← hpreimage, r.apply_symm_apply]

/-- Conjugation by a mover carries the stabilizer of its two marked points to
the stabilizer of their images. -/
theorem order1512_map_pair_stabilizer (I N : Subgroup (Perm Order1512Points))
    (hN : N = I ⊓ MulAction.stabilizer (Perm Order1512Points) (none : Order1512Points))
    (t : Perm Order1512Points) (ht : t ∈ I) {a b : Order1512Points}
    (ha : t none = a) (hb : t b = none) :
    (N ⊓ MulAction.stabilizer (Perm Order1512Points) b).map (MulAut.conj t).toMonoidHom =
      N ⊓ MulAction.stabilizer (Perm Order1512Points) a := by
  have hinj : Function.Injective (MulAut.conj t).toMonoidHom := (MulAut.conj t).injective
  have hmap : I.map (MulAut.conj t).toMonoidHom = I :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer ht)
  have hstab (x : Order1512Points) :
      (MulAction.stabilizer (Perm Order1512Points) x).map (MulAut.conj t).toMonoidHom =
        MulAction.stabilizer (Perm Order1512Points) (t x) := by
    simpa only [Perm.smul_def] using
      (MulAction.stabilizer_smul_eq_stabilizer_map_conj t x).symm
  rw [hN, Subgroup.map_inf _ _ _ hinj, Subgroup.map_inf _ _ _ hinj, hmap, hstab none,
    hstab b, ha, hb]
  ext g
  simp only [Subgroup.mem_inf]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

end Erdos1160
