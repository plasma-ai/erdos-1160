module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.NormNum

/-!
# Permutation normalizers of split tori with one or two regular orbits
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem torus_normalizer_dvd_centralizer_mul_totient {X : Type*} [Fintype X]
    (s : Perm X) {m : ℕ} (hm : orderOf s = m) :
    Nat.card (normalizer (zpowers s : Set (Perm X))) ∣
      Nat.card (centralizer ({s} : Set (Perm X))) * m.totient := by
  let C := zpowers s
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker = Nat.card (centralizer ({s} : Set (Perm X))) := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Perm X)))).toEquiv]
    dsimp [C]
    rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  have hAut : Nat.card (MulAut C) = m.totient := by
    rw [IsCyclic.card_mulAut, show Nat.card C = m from (Nat.card_zpowers s).trans hm]
  have hrange : Nat.card f.range ∣ m.totient := hAut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f, hker]
  exact Nat.mul_dvd_mul_left _ hrange

/-- A cyclic group acting regularly on all `m` points has a permutation
normalizer of order dividing `m * φ(m)`. -/
theorem torus_normalizer_dvd_of_one_cycle {X : Type*} [Fintype X] [DecidableEq X]
    (s : Perm X) {m : ℕ} (hX : Fintype.card X = m) (hm : orderOf s = m)
    (ht : s.cycleType = {m}) :
    Nat.card (normalizer (zpowers s : Set (Perm X))) ∣ m * m.totient := by
  have h := torus_normalizer_dvd_centralizer_mul_totient s hm
  have hC : Nat.card (centralizer ({s} : Set (Perm X))) = m := by
    rw [Perm.nat_card_centralizer, ht, hX]
    simp
  rwa [hC] at h

/-- Two regular cyclic orbits have a permutation normalizer of order
dividing `2 * m ^ 2 * φ(m)`. -/
theorem torus_normalizer_dvd_of_two_cycles {X : Type*} [Fintype X] [DecidableEq X]
    (s : Perm X) {m : ℕ} (hX : Fintype.card X = 2 * m) (hm : orderOf s = m)
    (ht : s.cycleType = {m, m}) :
    Nat.card (normalizer (zpowers s : Set (Perm X))) ∣ 2 * m ^ 2 * m.totient := by
  have h := torus_normalizer_dvd_centralizer_mul_totient s hm
  have hC : Nat.card (centralizer ({s} : Set (Perm X))) = 2 * m ^ 2 := by
    rw [Perm.nat_card_centralizer, ht, hX]
    simp [two_mul, pow_two, mul_two]
  rwa [hC] at h

/-- If an outer group is obtained after cancelling the inner torus of
order `m`, the one-orbit bound leaves at most `φ(m)` outer choices. -/
theorem outer_order_le_of_one_torus_orbit {X : Type*} [Fintype X] [DecidableEq X]
    (s : Perm X) {m u : ℕ} (hX : Fintype.card X = m) (hm : orderOf s = m)
    (ht : s.cycleType = {m}) (h : m * u ≤ Nat.card (normalizer (zpowers s : Set (Perm X)))) :
    u ≤ m := by
  have hpos : 0 < m := hm ▸ orderOf_pos s
  have hd := torus_normalizer_dvd_of_one_cycle s hX hm ht
  have hN := Nat.le_of_dvd (Nat.mul_pos hpos (Nat.totient_pos.mpr hpos)) hd
  exact (Nat.le_of_mul_le_mul_left (h.trans hN) hpos).trans (Nat.totient_le _)

/-- If an outer group is obtained after cancelling the inner torus of
order `m`, the two-orbit bound leaves at most `2 * m ^ 2` outer choices. -/
theorem outer_order_le_of_two_torus_orbits {X : Type*} [Fintype X] [DecidableEq X]
    (s : Perm X) {m u : ℕ} (hX : Fintype.card X = 2 * m) (hm : orderOf s = m)
    (ht : s.cycleType = {m, m}) (h : m * u ≤ Nat.card (normalizer (zpowers s : Set (Perm X)))) :
    u ≤ 2 * m ^ 2 := by
  have hpos : 0 < m := hm ▸ orderOf_pos s
  have hd := torus_normalizer_dvd_of_two_cycles s hX hm ht
  have hN := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hpos 2))
    (Nat.totient_pos.mpr hpos)) hd
  apply Nat.le_of_mul_le_mul_left (c := m) _ hpos
  exact (h.trans hN).trans ((Nat.mul_le_mul_left _ (Nat.totient_le m)).trans_eq (Nat.mul_comm _ _))

end Erdos1160

/-- info: 'Erdos1160.outer_order_le_of_two_torus_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.outer_order_le_of_two_torus_orbits
