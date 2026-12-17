module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The marked Sylow thirteen stabilizer at order 1092

An 13-cycle fixes the marked point. Subgroups of its normalizer containing
the cycle group are determined by their orders.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The marked point in the degree-fourteen action. -/
def order1092MarkedPoint : Fin 14 := 13

/-- An 13-cycle fixing the marked point. -/
def order1092Cycle : Perm (Fin 14) := Fin.cycleRange 12

theorem cycleType_order1092Cycle : order1092Cycle.cycleType = {13} := by
  unfold order1092Cycle
  rw [Fin.cycleType_cycleRange (by decide : (12 : Fin 14) ≠ 0)]
  rfl

theorem orderOf_order1092Cycle : orderOf order1092Cycle = 13 := by
  rw [← Perm.lcm_cycleType, cycleType_order1092Cycle]
  decide

theorem order1092Cycle_fixed : order1092Cycle order1092MarkedPoint = order1092MarkedPoint := by
  decide +kernel

theorem isCycle_order1092Cycle : order1092Cycle.IsCycle :=
  Fin.isCycle_cycleRange (by decide)

/-- The cyclic Sylow image in the marked permutation model. -/
def order1092PrimeSubgroup : Subgroup (Perm (Fin 14)) := zpowers order1092Cycle

theorem card_order1092PrimeSubgroup : Nat.card order1092PrimeSubgroup = 13 := by
  rw [order1092PrimeSubgroup, Nat.card_zpowers, orderOf_order1092Cycle]

theorem centralizer_order1092PrimeSubgroup :
    centralizer (order1092PrimeSubgroup : Set (Perm (Fin 14))) = order1092PrimeSubgroup := by
  have hcard : Nat.card (centralizer (order1092PrimeSubgroup : Set (Perm (Fin 14)))) = 13 := by
    rw [order1092PrimeSubgroup, zpowers_eq_closure, centralizer_closure,
      Perm.nat_card_centralizer, cycleType_order1092Cycle, Fintype.card_fin]
    decide
  refine Eq.symm (eq_of_le_of_card_ge ?_ (by rw [hcard, card_order1092PrimeSubgroup]))
  rw [order1092PrimeSubgroup, zpowers_eq_closure, centralizer_closure, closure_le]
  rintro _ (rfl : _ = order1092Cycle)
  exact mem_centralizer_singleton_iff.mpr rfl

theorem isCyclic_mulAut_order1092PrimeSubgroup : IsCyclic (MulAut order1092PrimeSubgroup) := by
  let : IsCyclic order1092PrimeSubgroup := isCyclic_zpowers _
  have h : IsCyclic (ZMod (Nat.card order1092PrimeSubgroup))ˣ := by
    rw [card_order1092PrimeSubgroup]
    exact ZMod.isCyclic_units_prime (by decide)
  exact (IsCyclic.mulAutMulEquiv order1092PrimeSubgroup).isCyclic.mpr h

/-- Above the fixed Sylow subgroup, a subgroup of its normalizer is
specified uniquely by its order. -/
private theorem order1092_stabilizer_eq_of_card_eq {A B : Subgroup (Perm (Fin 14))}
    (hPA : order1092PrimeSubgroup ≤ A) (hPB : order1092PrimeSubgroup ≤ B)
    (hAN : A ≤ normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))))
    (hBN : B ≤ normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))))
    (hcard : Nat.card A = Nat.card B) : A = B := by
  let N := normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14)))
  let π := order1092PrimeSubgroup.normalizerMonoidHom
  let A' := A.subgroupOf N
  let B' := B.subgroupOf N
  have hker : π.ker = order1092PrimeSubgroup.subgroupOf N := by
    change order1092PrimeSubgroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, centralizer_order1092PrimeSubgroup]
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
  let := isCyclic_mulAut_order1092PrimeSubgroup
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

theorem order1092Cycle_fixed_iff (i : Fin 14) :
    order1092Cycle i = i ↔ i = order1092MarkedPoint := by
  revert i
  decide +kernel

/-- The selected subgroup of order 78 containing the marked Sylow subgroup
inside its normalizer, when such a subgroup exists. -/
noncomputable def order1092MarkedStabilizer : Subgroup (Perm (Fin 14)) := by
  classical
  exact if h : ∃ S : Subgroup (Perm (Fin 14)), order1092PrimeSubgroup ≤ S ∧
    S ≤ normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))) ∧ Nat.card S = 78 then
      h.choose
    else ⊥

/-- Every subgroup of order 78 with the required Sylow subgroup is the
selected stabilizer. -/
theorem order1092_marked_stabilizer_eq {S : Subgroup (Perm (Fin 14))}
    (hP : order1092PrimeSubgroup ≤ S)
    (hN : S ≤ normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))))
    (hcard : Nat.card S = 78) : order1092MarkedStabilizer = S := by
  classical
  have hex : ∃ S : Subgroup (Perm (Fin 14)), order1092PrimeSubgroup ≤ S ∧
      S ≤ normalizer (order1092PrimeSubgroup : Set (Perm (Fin 14))) ∧ Nat.card S = 78 :=
    ⟨S, hP, hN, hcard⟩
  rw [order1092MarkedStabilizer, dite_eq_left hex]
  exact order1092_stabilizer_eq_of_card_eq hex.choose_spec.1 hP hex.choose_spec.2.1 hN
    (hex.choose_spec.2.2.trans hcard.symm)

end Erdos1160

/-- info: 'Erdos1160.order1092_marked_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1092_marked_stabilizer_eq
