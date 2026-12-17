module

public import Erdos1160.CoordinatewiseAutomorphism
public import Erdos1160.FixedSocleOuterCount
public import Erdos1160.OuterSocleInventoryArithmetic
public import Erdos1160.PiSimpleCoordinateAction

public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Coset.Card

/-!
# Outer automorphism orders of products of nonabelian simple groups
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem card_mulAut_eq_card_outer_mul_card {T : Type*} [Group T] [Finite T]
    (hc : Subgroup.center T = ⊥) :
    Nat.card (MulAut T) = Nat.card (OuterAutomorphismGroup T) * Nat.card T := by
  let c := MulAut.conj (G := T)
  have hi : Function.Injective c := by
    apply (MonoidHom.ker_eq_bot_iff c).mp
    refine le_antisymm ?_ bot_le
    intro x hx
    have he := MonoidHom.mem_ker.mp hx
    have hcenter : x ∈ Subgroup.center T := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      have h := DFunLike.congr_fun he y
      change x * y * x⁻¹ = y at h
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    simpa only [hc] using hcenter
  have h := c.range.card_eq_card_quotient_mul_card_subgroup
  have hr : Nat.card c.range = Nat.card T := Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv
  exact h.trans (congrArg (Nat.card (OuterAutomorphismGroup T) * ·) hr)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → Type*)
  [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, IsSimpleGroup (G i)]

omit [Fintype ι] [∀ i, Finite (G i)] [∀ i, IsSimpleGroup (G i)] in
private theorem center_pi_simple_eq_bot (hc : ∀ i, Subgroup.center (G i) = ⊥) :
    Subgroup.center (∀ i, G i) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Subgroup.mem_bot]
  funext i
  have hi : x i ∈ Subgroup.center (G i) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have h := congrFun (Subgroup.mem_center_iff.mp hx (Pi.mulSingle i y)) i
    simpa only [Pi.mul_apply, Pi.mulSingle_eq_same] using h
  rw [hc i, Subgroup.mem_bot] at hi
  exact hi

/-- The order of the outer automorphism group is the product of the outer
orders of the factors, multiplied by the order of the coordinate action. -/
theorem card_outer_pi_eq_prod_mul_coordinate_range
    (hNonabelian : ∀ i, ¬ IsMulCommutative (G i)) :
    Nat.card (OuterAutomorphismGroup (∀ i, G i)) =
      (∏ i, Nat.card (OuterAutomorphismGroup (G i))) *
        Nat.card (piSimpleCoordinatePerm G hNonabelian).range := by
  let P := ∀ i, G i
  let f := piSimpleCoordinatePerm G hNonabelian
  let : Finite (MulAut P) := Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  have hc (i : ι) : Subgroup.center (G i) = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (G i))).resolve_right
      (fun h => hNonabelian i (Subgroup.center_eq_top_iff.mp h))
  have hker : f.ker = (coordinatewiseMulAut G).range := by
    ext φ
    exact (mem_piSimpleCoordinatePerm_ker_iff G hNonabelian φ).trans
      (mem_range_coordinatewiseMulAut_iff G φ).symm
  have hkcard : Nat.card f.ker = ∏ i, Nat.card (MulAut (G i)) := by
    rw [hker, ← Nat.card_pi]
    exact Nat.card_congr (MonoidHom.ofInjective (coordinatewiseMulAut_injective G)).symm.toEquiv
  have hprod : (∏ i, Nat.card (MulAut (G i))) =
      (∏ i, Nat.card (OuterAutomorphismGroup (G i))) * Nat.card P := by
    calc
      _ = ∏ i, Nat.card (OuterAutomorphismGroup (G i)) * Nat.card (G i) :=
        prod_congr rfl fun i _ => card_mulAut_eq_card_outer_mul_card (hc i)
      _ = _ := by rw [prod_mul_distrib, show Nat.card P = ∏ i, Nat.card (G i) from Nat.card_pi]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P))
  calc
    Nat.card P * Nat.card (OuterAutomorphismGroup P) = Nat.card (MulAut P) := by
      rw [Nat.mul_comm, card_mulAut_eq_card_outer_mul_card (center_pi_simple_eq_bot G hc)]
    _ = Nat.card f.ker * Nat.card f.range := (Subgroup.card_ker_mul_card_range f).symm
    _ = _ := by rw [hkcard, hprod]; ac_rfl

/-- The coordinate action contributes a divisor of the factorial of the
number of factors, even when some factors are isomorphic. -/
theorem card_outer_pi_dvd_prod_mul_factorial (hNonabelian : ∀ i, ¬ IsMulCommutative (G i)) :
    Nat.card (OuterAutomorphismGroup (∀ i, G i)) ∣
      (∏ i, Nat.card (OuterAutomorphismGroup (G i))) * (Nat.card ι).factorial := by
  rw [card_outer_pi_eq_prod_mul_coordinate_range G hNonabelian]
  refine Nat.mul_dvd_mul_left _ ?_
  rw [← Nat.card_perm]
  exact (piSimpleCoordinatePerm G hNonabelian).range.card_subgroup_dvd_card

omit [DecidableEq ι] [∀ i, Finite (G i)] [∀ i, IsSimpleGroup (G i)] in
private theorem prod_card_outer_le_sq (hsize : ∀ i,
    Nat.card (OuterAutomorphismGroup (G i)) ≤ Nat.card (G i) ^ 2) :
    (∏ i, Nat.card (OuterAutomorphismGroup (G i))) ≤ Nat.card (∀ i, G i) ^ 2 := by
  calc
    _ ≤ ∏ i, Nat.card (G i) ^ 2 := prod_le_prod fun i _ => hsize i
    _ = _ := by rw [prod_pow, Nat.card_pi]

/-- Pointwise bounds on the outer orders of simple factors give the
outer group order bound for their product. -/
theorem card_outer_pi_le_square_mul_factorial (hNonabelian : ∀ i, ¬ IsMulCommutative (G i))
    (hsize : ∀ i, Nat.card (OuterAutomorphismGroup (G i)) ≤ Nat.card (G i) ^ 2) :
    Nat.card (OuterAutomorphismGroup (∀ i, G i)) ≤
      Nat.card (∀ i, G i) ^ 2 * (Nat.card ι).factorial := by
  have hpos : 0 < (∏ i, Nat.card (OuterAutomorphismGroup (G i))) * (Nat.card ι).factorial :=
    Nat.mul_pos (prod_pos fun _ _ => Nat.card_pos) (Nat.factorial_pos _)
  exact (Nat.le_of_dvd hpos (card_outer_pi_dvd_prod_mul_factorial G hNonabelian)).trans
    (Nat.mul_le_mul_right _ (prod_card_outer_le_sq G hsize))

/-- The same bounds control the order of every ambient Sylow subgroup,
using the sharper prime-power bound for the coordinate permutation group. -/
theorem card_sylow_outer_pi_le_square_mul_two_pow (hNonabelian : ∀ i, ¬ IsMulCommutative (G i))
    (hsize : ∀ i, Nat.card (OuterAutomorphismGroup (G i)) ≤ Nat.card (G i) ^ 2)
    {p : ℕ} [Fact p.Prime] (Q : Sylow p (OuterAutomorphismGroup (∀ i, G i))) :
    Nat.card Q ≤ Nat.card (∀ i, G i) ^ 2 * 2 ^ Nat.card ι := by
  let B := ∏ i, Nat.card (OuterAutomorphismGroup (G i))
  let k := Nat.card ι
  have hB : 0 < B := prod_pos fun _ _ => Nat.card_pos
  have hd := Nat.ordProj_dvd_ordProj_of_dvd (mul_ne_zero hB.ne' (Nat.factorial_ne_zero k))
    (card_outer_pi_dvd_prod_mul_factorial G hNonabelian) p
  change p ^ (Nat.card (OuterAutomorphismGroup (∀ i, G i))).factorization p ∣
    p ^ (B * k.factorial).factorization p at hd
  have hp : p.Prime := Fact.out
  have h := Nat.le_of_dvd (pow_pos hp.pos _) hd
  rw [Nat.factorization_mul hB.ne' (Nat.factorial_ne_zero k), Finsupp.add_apply, pow_add] at h
  have hBpart : p ^ B.factorization p ≤ B := Nat.le_of_dvd hB (Nat.ordProj_dvd B p)
  rw [Q.card_eq_multiplicity]
  exact h.trans (Nat.mul_le_mul (hBpart.trans (prod_card_outer_le_sq G hsize))
    (pow_factorial_factorization_le_two_pow hp k))

end Erdos1160

/-- info: 'Erdos1160.card_outer_pi_dvd_prod_mul_factorial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_outer_pi_dvd_prod_mul_factorial
