module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The marked Sylow 31 stabilizer at order 2976

A 31-cycle fixes the marked point. Subgroups of its normalizer containing
the cycle group are determined by their orders.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The marked point in the degree-32 action. -/
def order2976MarkedPoint : Fin 32 := 31

/-- A 31-cycle fixing the marked point. -/
def order2976Cycle : Perm (Fin 32) := Fin.cycleRange 30

theorem cycleType_order2976Cycle : order2976Cycle.cycleType = {31} := by
  unfold order2976Cycle
  rw [Fin.cycleType_cycleRange (by decide : (30 : Fin 32) ≠ 0)]
  rfl

theorem orderOf_order2976Cycle : orderOf order2976Cycle = 31 := by
  rw [← Perm.lcm_cycleType, cycleType_order2976Cycle]
  decide

theorem order2976Cycle_fixed : order2976Cycle order2976MarkedPoint = order2976MarkedPoint := by
  decide +kernel

theorem isCycle_order2976Cycle : order2976Cycle.IsCycle :=
  Fin.isCycle_cycleRange (by decide)

/-- The cyclic Sylow image in the marked permutation model. -/
def order2976PrimeSubgroup : Subgroup (Perm (Fin 32)) := zpowers order2976Cycle

theorem card_order2976PrimeSubgroup : Nat.card order2976PrimeSubgroup = 31 := by
  rw [order2976PrimeSubgroup, Nat.card_zpowers, orderOf_order2976Cycle]

theorem centralizer_order2976PrimeSubgroup :
    centralizer (order2976PrimeSubgroup : Set (Perm (Fin 32))) = order2976PrimeSubgroup := by
  have hcard : Nat.card (centralizer (order2976PrimeSubgroup : Set (Perm (Fin 32)))) = 31 := by
    rw [order2976PrimeSubgroup, zpowers_eq_closure, centralizer_closure,
      Perm.nat_card_centralizer, cycleType_order2976Cycle, Fintype.card_fin]
    decide
  refine Eq.symm (eq_of_le_of_card_ge ?_ (by rw [hcard, card_order2976PrimeSubgroup]))
  rw [order2976PrimeSubgroup, zpowers_eq_closure, centralizer_closure, closure_le]
  rintro _ (rfl : _ = order2976Cycle)
  exact mem_centralizer_singleton_iff.mpr rfl

theorem isCyclic_mulAut_order2976PrimeSubgroup : IsCyclic (MulAut order2976PrimeSubgroup) := by
  let : IsCyclic order2976PrimeSubgroup := isCyclic_zpowers _
  have h : IsCyclic (ZMod (Nat.card order2976PrimeSubgroup))ˣ := by
    rw [card_order2976PrimeSubgroup]
    exact ZMod.isCyclic_units_prime (by decide)
  exact (IsCyclic.mulAutMulEquiv order2976PrimeSubgroup).isCyclic.mpr h

/-- Above the fixed Sylow subgroup, a subgroup of its normalizer is
specified uniquely by its order. -/
private theorem order2976_stabilizer_eq_of_card_eq {A B : Subgroup (Perm (Fin 32))}
    (hPA : order2976PrimeSubgroup ≤ A) (hPB : order2976PrimeSubgroup ≤ B)
    (hAN : A ≤ normalizer (order2976PrimeSubgroup : Set (Perm (Fin 32))))
    (hBN : B ≤ normalizer (order2976PrimeSubgroup : Set (Perm (Fin 32))))
    (hcard : Nat.card A = Nat.card B) : A = B := by
  let N := normalizer (order2976PrimeSubgroup : Set (Perm (Fin 32)))
  let π := order2976PrimeSubgroup.normalizerMonoidHom
  let A' := A.subgroupOf N
  let B' := B.subgroupOf N
  have hker : π.ker = order2976PrimeSubgroup.subgroupOf N := by
    change order2976PrimeSubgroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, centralizer_order2976PrimeSubgroup]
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
  let := isCyclic_mulAut_order2976PrimeSubgroup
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

theorem order2976Cycle_fixed_iff (i : Fin 32) :
    order2976Cycle i = i ↔ i = order2976MarkedPoint := by
  revert i
  decide +kernel

/-- The selected subgroup of order 93 containing the marked Sylow subgroup
inside its normalizer, when such a subgroup exists. -/
noncomputable def order2976MarkedStabilizer : Subgroup (Perm (Fin 32)) := by
  classical
  exact if h : ∃ S : Subgroup (Perm (Fin 32)), order2976PrimeSubgroup ≤ S ∧
    S ≤ normalizer (order2976PrimeSubgroup : Set (Perm (Fin 32))) ∧ Nat.card S = 93 then
      h.choose
    else ⊥

/-- Every subgroup of order 93 with the required Sylow subgroup is the
selected stabilizer. -/
theorem order2976_marked_stabilizer_eq {S : Subgroup (Perm (Fin 32))}
    (hP : order2976PrimeSubgroup ≤ S)
    (hN : S ≤ normalizer (order2976PrimeSubgroup : Set (Perm (Fin 32))))
    (hcard : Nat.card S = 93) : order2976MarkedStabilizer = S := by
  classical
  have hex : ∃ S : Subgroup (Perm (Fin 32)), order2976PrimeSubgroup ≤ S ∧
      S ≤ normalizer (order2976PrimeSubgroup : Set (Perm (Fin 32))) ∧ Nat.card S = 93 :=
    ⟨S, hP, hN, hcard⟩
  rw [order2976MarkedStabilizer, dite_eq_left hex]
  exact order2976_stabilizer_eq_of_card_eq hex.choose_spec.1 hP hex.choose_spec.2.1 hN
    (hex.choose_spec.2.2.trans hcard.symm)

end Erdos1160

/-- info: 'Erdos1160.order2976_marked_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2976_marked_stabilizer_eq
