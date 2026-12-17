module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# The marked Sylow eleven stabilizer at order 660

An 11-cycle fixes the marked point. Subgroups of its normalizer containing
the cycle group are determined by their orders.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The marked point in the degree-twelve action. -/
def order660MarkedPoint : Fin 12 := 11

/-- An 11-cycle fixing the marked point. -/
def order660Cycle : Perm (Fin 12) := Fin.cycleRange 10

theorem cycleType_order660Cycle : order660Cycle.cycleType = {11} := by
  unfold order660Cycle
  rw [Fin.cycleType_cycleRange (by decide : (10 : Fin 12) ≠ 0)]
  rfl

theorem orderOf_order660Cycle : orderOf order660Cycle = 11 := by
  rw [← Perm.lcm_cycleType, cycleType_order660Cycle]
  decide

theorem order660Cycle_fixed : order660Cycle order660MarkedPoint = order660MarkedPoint := by
  decide +kernel

theorem isCycle_order660Cycle : order660Cycle.IsCycle :=
  Fin.isCycle_cycleRange (by decide)

/-- The cyclic Sylow image in the marked permutation model. -/
def order660PrimeSubgroup : Subgroup (Perm (Fin 12)) := zpowers order660Cycle

theorem card_order660PrimeSubgroup : Nat.card order660PrimeSubgroup = 11 := by
  rw [order660PrimeSubgroup, Nat.card_zpowers, orderOf_order660Cycle]

private theorem centralizer_order660PrimeSubgroup :
    centralizer (order660PrimeSubgroup : Set (Perm (Fin 12))) = order660PrimeSubgroup := by
  have hcard : Nat.card (centralizer (order660PrimeSubgroup : Set (Perm (Fin 12)))) = 11 := by
    rw [order660PrimeSubgroup, zpowers_eq_closure, centralizer_closure,
      Perm.nat_card_centralizer, cycleType_order660Cycle, Fintype.card_fin]
    decide
  refine Eq.symm (eq_of_le_of_card_ge ?_ (by rw [hcard, card_order660PrimeSubgroup]))
  rw [order660PrimeSubgroup, zpowers_eq_closure, centralizer_closure, closure_le]
  rintro _ (rfl : _ = order660Cycle)
  exact mem_centralizer_singleton_iff.mpr rfl

private theorem isCyclic_mulAut_order660PrimeSubgroup : IsCyclic (MulAut order660PrimeSubgroup) := by
  let : IsCyclic order660PrimeSubgroup := isCyclic_zpowers _
  have h : IsCyclic (ZMod (Nat.card order660PrimeSubgroup))ˣ := by
    rw [card_order660PrimeSubgroup]
    exact ZMod.isCyclic_units_prime (by decide)
  exact (IsCyclic.mulAutMulEquiv order660PrimeSubgroup).isCyclic.mpr h

/-- Above the fixed Sylow subgroup, a subgroup of its normalizer is
specified uniquely by its order. -/
private theorem order660_stabilizer_eq_of_card_eq {A B : Subgroup (Perm (Fin 12))}
    (hPA : order660PrimeSubgroup ≤ A) (hPB : order660PrimeSubgroup ≤ B)
    (hAN : A ≤ normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))))
    (hBN : B ≤ normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))))
    (hcard : Nat.card A = Nat.card B) : A = B := by
  let N := normalizer (order660PrimeSubgroup : Set (Perm (Fin 12)))
  let π := order660PrimeSubgroup.normalizerMonoidHom
  let A' := A.subgroupOf N
  let B' := B.subgroupOf N
  have hker : π.ker = order660PrimeSubgroup.subgroupOf N := by
    change order660PrimeSubgroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, centralizer_order660PrimeSubgroup]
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
  let := isCyclic_mulAut_order660PrimeSubgroup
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

theorem order660Cycle_fixed_iff (i : Fin 12) :
    order660Cycle i = i ↔ i = order660MarkedPoint := by
  revert i
  decide +kernel

/-- The selected subgroup of order 55 containing the marked Sylow subgroup
inside its normalizer, when such a subgroup exists. -/
noncomputable def order660MarkedStabilizer : Subgroup (Perm (Fin 12)) := by
  classical
  exact if h : ∃ S : Subgroup (Perm (Fin 12)), order660PrimeSubgroup ≤ S ∧
    S ≤ normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))) ∧ Nat.card S = 55 then
      h.choose
    else ⊥

/-- Every subgroup of order 55 with the required Sylow subgroup is the
selected stabilizer. -/
theorem order660_marked_stabilizer_eq {S : Subgroup (Perm (Fin 12))}
    (hP : order660PrimeSubgroup ≤ S)
    (hN : S ≤ normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))))
    (hcard : Nat.card S = 55) : order660MarkedStabilizer = S := by
  classical
  have hex : ∃ S : Subgroup (Perm (Fin 12)), order660PrimeSubgroup ≤ S ∧
      S ≤ normalizer (order660PrimeSubgroup : Set (Perm (Fin 12))) ∧ Nat.card S = 55 :=
    ⟨S, hP, hN, hcard⟩
  rw [order660MarkedStabilizer, dite_eq_left hex]
  exact order660_stabilizer_eq_of_card_eq hex.choose_spec.1 hP hex.choose_spec.2.1 hN
    (hex.choose_spec.2.2.trans hcard.symm)

end Erdos1160

/-- info: 'Erdos1160.order660_marked_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order660_marked_stabilizer_eq
