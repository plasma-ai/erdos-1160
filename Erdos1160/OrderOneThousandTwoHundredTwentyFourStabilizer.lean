module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The marked Sylow seventeen stabilizer at order 1224

A seventeen-cycle fixes the marked point. Subgroups of its normalizer
containing the cycle group are determined by their orders.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The marked point in the degree-eighteen action. -/
def order1224MarkedPoint : Fin 18 := 17

/-- An 17-cycle fixing the marked point. -/
def order1224Cycle : Perm (Fin 18) := Fin.cycleRange 16

theorem cycleType_order1224Cycle : order1224Cycle.cycleType = {17} := by
  unfold order1224Cycle
  rw [Fin.cycleType_cycleRange (by decide : (16 : Fin 18) ≠ 0)]
  rfl

theorem orderOf_order1224Cycle : orderOf order1224Cycle = 17 := by
  rw [← Perm.lcm_cycleType, cycleType_order1224Cycle]
  decide

theorem isCycle_order1224Cycle : order1224Cycle.IsCycle :=
  Fin.isCycle_cycleRange (by decide)

/-- The cyclic Sylow image in the marked permutation model. -/
def order1224PrimeSubgroup : Subgroup (Perm (Fin 18)) := zpowers order1224Cycle

theorem card_order1224PrimeSubgroup : Nat.card order1224PrimeSubgroup = 17 := by
  rw [order1224PrimeSubgroup, Nat.card_zpowers, orderOf_order1224Cycle]

private theorem centralizer_order1224PrimeSubgroup :
    centralizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) = order1224PrimeSubgroup := by
  have hcard : Nat.card (centralizer (order1224PrimeSubgroup : Set (Perm (Fin 18)))) = 17 := by
    rw [order1224PrimeSubgroup, zpowers_eq_closure, centralizer_closure,
      Perm.nat_card_centralizer, cycleType_order1224Cycle, Fintype.card_fin]
    decide
  refine Eq.symm (eq_of_le_of_card_ge ?_ (by rw [hcard, card_order1224PrimeSubgroup]))
  rw [order1224PrimeSubgroup, zpowers_eq_closure, centralizer_closure, closure_le]
  rintro _ (rfl : _ = order1224Cycle)
  exact mem_centralizer_singleton_iff.mpr rfl

private theorem isCyclic_mulAut_order1224PrimeSubgroup : IsCyclic (MulAut order1224PrimeSubgroup) := by
  let : IsCyclic order1224PrimeSubgroup := isCyclic_zpowers _
  have h : IsCyclic (ZMod (Nat.card order1224PrimeSubgroup))ˣ := by
    rw [card_order1224PrimeSubgroup]
    exact ZMod.isCyclic_units_prime (by decide)
  exact (IsCyclic.mulAutMulEquiv order1224PrimeSubgroup).isCyclic.mpr h

/-- Above the fixed Sylow subgroup, a subgroup of its normalizer is
specified uniquely by its order. -/
private theorem order1224_stabilizer_eq_of_card_eq {A B : Subgroup (Perm (Fin 18))}
    (hPA : order1224PrimeSubgroup ≤ A) (hPB : order1224PrimeSubgroup ≤ B)
    (hAN : A ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hBN : B ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hcard : Nat.card A = Nat.card B) : A = B := by
  let N := normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18)))
  let π := order1224PrimeSubgroup.normalizerMonoidHom
  let A' := A.subgroupOf N
  let B' := B.subgroupOf N
  have hker : π.ker = order1224PrimeSubgroup.subgroupOf N := by
    change order1224PrimeSubgroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, centralizer_order1224PrimeSubgroup]
  have hAk : π.ker ≤ A' := hker.symm ▸ fun _ hx => hPA hx
  have hBk : π.ker ≤ B' := hker.symm ▸ fun _ hx => hPB hx
  have hAc : Nat.card A' = Nat.card A := Nat.card_congr (subgroupOfEquivOfLe hAN).toEquiv
  have hBc : Nat.card B' = Nat.card B := Nat.card_congr (subgroupOfEquivOfLe hBN).toEquiv
  have hprodA : Nat.card π.ker * Nat.card (A'.map π) = Nat.card A' := by
    have h := card_ker_mul_card_range (π.comp A'.subtype)
    rw [MonoidHom.range_comp, range_subtype] at h
    change Nat.card (π.ker.subgroupOf A') * Nat.card (A'.map π) = Nat.card A' at h
    rw [Nat.card_congr (subgroupOfEquivOfLe hAk).toEquiv] at h
    exact h
  have hprodB : Nat.card π.ker * Nat.card (B'.map π) = Nat.card B' := by
    have h := card_ker_mul_card_range (π.comp B'.subtype)
    rw [MonoidHom.range_comp, range_subtype] at h
    change Nat.card (π.ker.subgroupOf B') * Nat.card (B'.map π) = Nat.card B' at h
    rw [Nat.card_congr (subgroupOfEquivOfLe hBk).toEquiv] at h
    exact h
  let := isCyclic_mulAut_order1224PrimeSubgroup
  have hmaps : A'.map π = B'.map π := IsCyclic.subgroup_eq_iff_card_eq.mpr
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos (hprodA.trans (hAc.trans (hcard.trans (hBc.symm.trans hprodB.symm)))))
  have hsub : A' = B' := by
    calc
      A' = (A'.map π).comap π := (comap_map_eq_self hAk).symm
      _ = (B'.map π).comap π := congrArg (comap π) hmaps
      _ = B' := comap_map_eq_self hBk
  have hmapsN := congrArg (map N.subtype) hsub
  change (A.subgroupOf N).map N.subtype = (B.subgroupOf N).map N.subtype at hmapsN
  rwa [map_subgroupOf_eq_of_le hAN, map_subgroupOf_eq_of_le hBN] at hmapsN

theorem order1224Cycle_fixed_iff (i : Fin 18) :
    order1224Cycle i = i ↔ i = order1224MarkedPoint := by
  revert i
  decide +kernel

/-- The selected subgroup of order 68 containing the marked Sylow subgroup
inside its normalizer, when such a subgroup exists. -/
noncomputable def order1224MarkedStabilizer : Subgroup (Perm (Fin 18)) := by
  classical
  exact if h : ∃ S : Subgroup (Perm (Fin 18)), order1224PrimeSubgroup ≤ S ∧
    S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) ∧ Nat.card S = 68 then
      h.choose
    else ⊥

/-- Every subgroup of order 68 with the required Sylow subgroup is the
selected stabilizer. -/
theorem order1224_marked_stabilizer_eq {S : Subgroup (Perm (Fin 18))}
    (hP : order1224PrimeSubgroup ≤ S)
    (hN : S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))))
    (hcard : Nat.card S = 68) : order1224MarkedStabilizer = S := by
  classical
  have hex : ∃ S : Subgroup (Perm (Fin 18)), order1224PrimeSubgroup ≤ S ∧
      S ≤ normalizer (order1224PrimeSubgroup : Set (Perm (Fin 18))) ∧ Nat.card S = 68 :=
    ⟨S, hP, hN, hcard⟩
  rw [order1224MarkedStabilizer, dite_eq_left hex]
  exact order1224_stabilizer_eq_of_card_eq hex.choose_spec.1 hP hex.choose_spec.2.1 hN
    (hex.choose_spec.2.2.trans hcard.symm)

end Erdos1160

/-- info: 'Erdos1160.order1224_marked_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1224_marked_stabilizer_eq
