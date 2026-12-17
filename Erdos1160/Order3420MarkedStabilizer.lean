module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The marked Sylow nineteen stabilizer at order 3420

A 19-cycle fixes the marked point. Subgroups of its normalizer containing
the cycle group are determined by their orders.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The marked point in the degree-twenty action. -/
def order3420MarkedPoint : Fin 20 := 19

/-- A 19-cycle fixing the marked point. -/
def order3420Cycle : Perm (Fin 20) := Fin.cycleRange 18

theorem cycleType_order3420Cycle : order3420Cycle.cycleType = {19} := by
  unfold order3420Cycle
  rw [Fin.cycleType_cycleRange (by decide : (18 : Fin 20) ≠ 0)]
  rfl

theorem orderOf_order3420Cycle : orderOf order3420Cycle = 19 := by
  rw [← Perm.lcm_cycleType, cycleType_order3420Cycle]
  decide

theorem order3420Cycle_fixed : order3420Cycle order3420MarkedPoint = order3420MarkedPoint := by
  decide +kernel

theorem isCycle_order3420Cycle : order3420Cycle.IsCycle :=
  Fin.isCycle_cycleRange (by decide)

/-- The cyclic Sylow image in the marked permutation model. -/
def order3420PrimeSubgroup : Subgroup (Perm (Fin 20)) := zpowers order3420Cycle

theorem card_order3420PrimeSubgroup : Nat.card order3420PrimeSubgroup = 19 := by
  rw [order3420PrimeSubgroup, Nat.card_zpowers, orderOf_order3420Cycle]

theorem centralizer_order3420PrimeSubgroup :
    centralizer (order3420PrimeSubgroup : Set (Perm (Fin 20))) = order3420PrimeSubgroup := by
  have hcard : Nat.card (centralizer (order3420PrimeSubgroup : Set (Perm (Fin 20)))) = 19 := by
    rw [order3420PrimeSubgroup, zpowers_eq_closure, centralizer_closure,
      Perm.nat_card_centralizer, cycleType_order3420Cycle, Fintype.card_fin]
    decide
  refine Eq.symm (eq_of_le_of_card_ge ?_ (by rw [hcard, card_order3420PrimeSubgroup]))
  rw [order3420PrimeSubgroup, zpowers_eq_closure, centralizer_closure, closure_le]
  rintro _ (rfl : _ = order3420Cycle)
  exact mem_centralizer_singleton_iff.mpr rfl

theorem isCyclic_mulAut_order3420PrimeSubgroup : IsCyclic (MulAut order3420PrimeSubgroup) := by
  let : IsCyclic order3420PrimeSubgroup := isCyclic_zpowers _
  have h : IsCyclic (ZMod (Nat.card order3420PrimeSubgroup))ˣ := by
    rw [card_order3420PrimeSubgroup]
    exact ZMod.isCyclic_units_prime (by decide)
  exact (IsCyclic.mulAutMulEquiv order3420PrimeSubgroup).isCyclic.mpr h

/-- Above the fixed Sylow subgroup, a subgroup of its normalizer is
specified uniquely by its order. -/
private theorem order3420_stabilizer_eq_of_card_eq {A B : Subgroup (Perm (Fin 20))}
    (hPA : order3420PrimeSubgroup ≤ A) (hPB : order3420PrimeSubgroup ≤ B)
    (hAN : A ≤ normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20))))
    (hBN : B ≤ normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20))))
    (hcard : Nat.card A = Nat.card B) : A = B := by
  let N := normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20)))
  let π := order3420PrimeSubgroup.normalizerMonoidHom
  let A' := A.subgroupOf N
  let B' := B.subgroupOf N
  have hker : π.ker = order3420PrimeSubgroup.subgroupOf N := by
    change order3420PrimeSubgroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, centralizer_order3420PrimeSubgroup]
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
  let := isCyclic_mulAut_order3420PrimeSubgroup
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

theorem order3420Cycle_fixed_iff (i : Fin 20) :
    order3420Cycle i = i ↔ i = order3420MarkedPoint := by
  revert i
  decide +kernel

/-- The selected subgroup of order 171 containing the marked Sylow subgroup
inside its normalizer, when such a subgroup exists. -/
noncomputable def order3420MarkedStabilizer : Subgroup (Perm (Fin 20)) := by
  classical
  exact if h : ∃ S : Subgroup (Perm (Fin 20)), order3420PrimeSubgroup ≤ S ∧
    S ≤ normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20))) ∧ Nat.card S = 171 then
      h.choose
    else ⊥

/-- Every subgroup of order 171 with the required Sylow subgroup is the
selected stabilizer. -/
theorem order3420_marked_stabilizer_eq {S : Subgroup (Perm (Fin 20))}
    (hP : order3420PrimeSubgroup ≤ S)
    (hN : S ≤ normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20))))
    (hcard : Nat.card S = 171) : order3420MarkedStabilizer = S := by
  classical
  have hex : ∃ S : Subgroup (Perm (Fin 20)), order3420PrimeSubgroup ≤ S ∧
      S ≤ normalizer (order3420PrimeSubgroup : Set (Perm (Fin 20))) ∧ Nat.card S = 171 :=
    ⟨S, hP, hN, hcard⟩
  rw [order3420MarkedStabilizer, dite_eq_left hex]
  exact order3420_stabilizer_eq_of_card_eq hex.choose_spec.1 hP hex.choose_spec.2.1 hN
    (hex.choose_spec.2.2.trans hcard.symm)

end Erdos1160

/-- info: 'Erdos1160.order3420_marked_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3420_marked_stabilizer_eq
