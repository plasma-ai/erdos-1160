module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Marking a prime cycle in three prime-successor actions -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.SeedFifteen

/-- The three exponent-fifteen orders with a small cyclic two-point stabilizer. -/
inductive PrimePairRow
  | order18960
  | order25560
  | order32040

namespace PrimePairRow

def p : PrimePairRow → ℕ
  | .order18960 => 79
  | .order25560 => 71
  | .order32040 => 89

def h : PrimePairRow → ℕ
  | .order18960 => 3
  | .order25560 => 5
  | .order32040 => 4

def order (r : PrimePairRow) := r.p * (r.p + 1) * r.h
def index (r : PrimePairRow) := (r.p + 1) * r.h
def stabilizerOrder (r : PrimePairRow) := r.p * r.h
def orbits (r : PrimePairRow) := (r.p - 1) / r.h
def centralizerOrder (r : PrimePairRow) := 2 * r.h ^ r.orbits * r.orbits.factorial
def normalizerBudget (r : PrimePairRow) := r.centralizerOrder * r.h.totient
def price (r : PrimePairRow) := r.normalizerBudget / r.h

abbrev Points (r : PrimePairRow) := Fin (r.p + 1)

theorem h_pos (r : PrimePairRow) : 0 < r.h := by cases r <;> decide

theorem prime (r : PrimePairRow) : r.p.Prime := by cases r <;> decide
def cycleTop (r : PrimePairRow) : Fin (r.p+1) := ⟨r.p-1,by omega⟩

end PrimePairRow
end Erdos1160.SeedFifteen

namespace Erdos1160.SeedFifteen.PrimePairRow

variable (r : PrimePairRow)

/-- The last point is fixed by the marked prime cycle. -/
def markedPoint : Fin (r.p + 1) := Fin.last r.p

/-- The prime cycle permutes the unmarked points. -/
def primeCycle : Perm r.Points := Fin.cycleRange r.cycleTop

theorem cycleType_primeCycle : r.primeCycle.cycleType = {r.p} := by
  unfold primeCycle
  rw [Fin.cycleType_cycleRange (by cases r <;> decide : r.cycleTop ≠ 0)]
  cases r <;> rfl

theorem orderOf_primeCycle : orderOf r.primeCycle = r.p := by
  rw [← Perm.lcm_cycleType, r.cycleType_primeCycle]
  cases r <;> decide

theorem primeCycle_fixed : r.primeCycle r.markedPoint = r.markedPoint := by
  cases r <;> decide +kernel

theorem isCycle_primeCycle : r.primeCycle.IsCycle :=
  Fin.isCycle_cycleRange (by cases r <;> decide)

/-- The cyclic Sylow image in the marked permutation model. -/
def primeGroup : Subgroup (Perm r.Points) := zpowers r.primeCycle

theorem card_primeGroup : Nat.card r.primeGroup = r.p := by
  rw [primeGroup, Nat.card_zpowers, r.orderOf_primeCycle]

theorem centralizer_primeGroup :
    centralizer (r.primeGroup : Set (Perm r.Points)) = r.primeGroup := by
  have hcard : Nat.card (centralizer (r.primeGroup : Set (Perm r.Points))) = r.p := by
    rw [primeGroup, zpowers_eq_closure, centralizer_closure,
      Perm.nat_card_centralizer, r.cycleType_primeCycle, Fintype.card_fin]
    cases r <;> decide
  refine Eq.symm (eq_of_le_of_card_ge ?_ (by rw [hcard, r.card_primeGroup]))
  rw [primeGroup, zpowers_eq_closure, centralizer_closure, closure_le]
  rintro _ (rfl : _ = r.primeCycle)
  exact mem_centralizer_singleton_iff.mpr rfl

theorem isCyclic_mulAut_primeGroup : IsCyclic (MulAut r.primeGroup) := by
  let : IsCyclic r.primeGroup := isCyclic_zpowers _
  have h : IsCyclic (ZMod (Nat.card r.primeGroup))ˣ := by
    rw [r.card_primeGroup]
    exact ZMod.isCyclic_units_prime r.prime
  exact (IsCyclic.mulAutMulEquiv r.primeGroup).isCyclic.mpr h

/-- Above the fixed Sylow subgroup, a subgroup of its normalizer is
specified uniquely by its order. -/
private theorem stabilizer_eq_of_card_eq {A B : Subgroup (Perm r.Points)}
    (hPA : r.primeGroup ≤ A) (hPB : r.primeGroup ≤ B)
    (hAN : A ≤ normalizer (r.primeGroup : Set (Perm r.Points)))
    (hBN : B ≤ normalizer (r.primeGroup : Set (Perm r.Points)))
    (hcard : Nat.card A = Nat.card B) : A = B := by
  let N := normalizer (r.primeGroup : Set (Perm r.Points))
  let π := r.primeGroup.normalizerMonoidHom
  let A' := A.subgroupOf N
  let B' := B.subgroupOf N
  have hker : π.ker = r.primeGroup.subgroupOf N := by
    change r.primeGroup.normalizerMonoidHom.ker = _
    rw [normalizerMonoidHom_ker, r.centralizer_primeGroup]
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
  let := r.isCyclic_mulAut_primeGroup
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

theorem primeCycle_fixed_iff (i : r.Points) :
    r.primeCycle i = i ↔ i = r.markedPoint := by
  revert i
  cases r <;> decide +kernel

/-- The selected subgroup of the prescribed order containing the marked Sylow subgroup
inside its normalizer, when such a subgroup exists. -/
noncomputable def markedStabilizer : Subgroup (Perm r.Points) := by
  classical
  exact if h : ∃ S : Subgroup (Perm r.Points), r.primeGroup ≤ S ∧
    S ≤ normalizer (r.primeGroup : Set (Perm r.Points)) ∧ Nat.card S = r.stabilizerOrder then
      h.choose
    else ⊥

/-- Every subgroup of the prescribed order with the required Sylow subgroup is the
selected stabilizer. -/
theorem marked_stabilizer_eq {S : Subgroup (Perm r.Points)}
    (hP : r.primeGroup ≤ S)
    (hN : S ≤ normalizer (r.primeGroup : Set (Perm r.Points)))
    (hcard : Nat.card S = r.stabilizerOrder) : r.markedStabilizer = S := by
  classical
  have hex : ∃ S : Subgroup (Perm r.Points), r.primeGroup ≤ S ∧
      S ≤ normalizer (r.primeGroup : Set (Perm r.Points)) ∧ Nat.card S = r.stabilizerOrder :=
    ⟨S, hP, hN, hcard⟩
  rw [markedStabilizer, dite_eq_left hex]
  exact r.stabilizer_eq_of_card_eq hex.choose_spec.1 hP hex.choose_spec.2.1 hN
    (hex.choose_spec.2.2.trans hcard.symm)

end Erdos1160.SeedFifteen.PrimePairRow
