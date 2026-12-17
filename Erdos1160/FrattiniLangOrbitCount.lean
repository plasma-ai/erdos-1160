module

public import Erdos1160.FrattiniOrbitCentralizer
public import Erdos1160.RankFourFixedFreeFrattiniMarking

import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group

/-!
# Frattini centralizers counted on rotation displacements

A displacement has one coset of the fixed subgroup as its fibre. If
displacements and their orbits generate the group, only the displacements
available inside the Frattini subgroup are needed for each lift coordinate.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G]

/-- The Lang map sending an element to its displacement under an automorphism. -/
def automorphismDisplacement (a : MulAut G) (x : G) : G :=
  x⁻¹ * a x

theorem automorphismDisplacement_eq_iff (a : MulAut G) {x y : G} :
    automorphismDisplacement a x = automorphismDisplacement a y ↔ a (y * x⁻¹) = y * x⁻¹ := by
  unfold automorphismDisplacement
  rw [map_mul, map_inv]
  constructor
  · intro h
    calc
      a y * (a x)⁻¹ = y * (y⁻¹ * a y) * (a x)⁻¹ := by group
      _ = y * (x⁻¹ * a x) * (a x)⁻¹ := by rw [h]
      _ = y * x⁻¹ := by group
  · intro h
    calc
      x⁻¹ * a x = y⁻¹ * (y * x⁻¹) * a x := by group
      _ = y⁻¹ * (a y * (a x)⁻¹) * a x := by rw [h]
      _ = y⁻¹ * a y := by group

/-- On a finite group with no nonidentity fixed point, the Lang map is onto. -/
theorem automorphismDisplacement_surjective [Finite G] (a : MulAut G)
    (hfree : ∀ x, a x = x → x = 1) : Function.Surjective (automorphismDisplacement a) :=
  Finite.surjective_of_injective fun _ _ h =>
    (mul_inv_eq_one.mp (hfree _ ((automorphismDisplacement_eq_iff a).mp h))).symm

/-- The displacement range is in bijection with the right cosets of the fixed subgroup. -/
theorem card_automorphismDisplacement_range_mul_fixed [Finite G] (a : MulAut G) :
    Nat.card (Set.range (automorphismDisplacement a)) * Nat.card {x : G // a x = x} =
      Nat.card G := by
  let F := a.toMonoidHom.eqLocus (MonoidHom.id G)
  let f : Quotient (QuotientGroup.rightRel F) → Set.range (automorphismDisplacement a) :=
    Quotient.lift (fun x => ⟨automorphismDisplacement a x, ⟨x, rfl⟩⟩) (by
      intro _ _ h
      apply Subtype.ext
      exact (automorphismDisplacement_eq_iff a).2 (QuotientGroup.rightRel_apply.mp h))
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro u v h
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr ((automorphismDisplacement_eq_iff a).mp
        (congrArg Subtype.val h))
    · rintro ⟨y, x, rfl⟩
      exact ⟨Quotient.mk _ x, rfl⟩
  have hc : Nat.card (Set.range (automorphismDisplacement a)) = Nat.card (G ⧸ F) :=
    (Nat.card_congr (Equiv.ofBijective f hf).symm).trans
      (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel F))
  rw [hc]
  exact F.card_eq_card_quotient_mul_card_subgroup.symm

/-- The quotient marking of a displacement is the displacement of the quotient marking. -/
theorem frattini_mk_automorphismDisplacement (a : MulAut G) (x : G) :
    QuotientGroup.mk' (frattini G) (automorphismDisplacement a x) =
      automorphismDisplacement (frattiniQuotientMulAut G a) (QuotientGroup.mk' (frattini G) x) := by
  unfold automorphismDisplacement
  rw [map_mul, map_inv]
  rfl

/-- A centralizer acting trivially on the Frattini quotient injects into one
Frattini displacement range for each generating orbit. -/
theorem card_frattini_kernel_centralizer_le_of_lang_orbit_generators
    [Finite G] {I : Type*} [Finite I] (a : MulAut G) (r : ℕ) (x : I → G)
    (hgen : closure (Set.range (fun i : Fin r × I =>
      (a ^ (i.1 : ℕ)) (automorphismDisplacement a (x i.2)))) = ⊤) :
    Nat.card ((centralizer ({a} : Set (MulAut G))).subgroupOf (frattiniQuotientMulAut G).ker) ≤
      (Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut G a)))) ^ Nat.card I := by
  let H := (frattiniQuotientMulAut G).ker
  let C := (centralizer ({a} : Set (MulAut G))).subgroupOf H
  let ar := frattiniSubgroupAut G a
  let f (c : C) : MulAut G := (c.val : MulAut G)
  have hcomm (c : C) : Commute (f c) a :=
    mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp c.property)
  let delta (c : C) (i : I) : frattini G :=
    ⟨f c (x i) / x i, QuotientGroup.eq_iff_div_mem.mp
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp c.val.property) (QuotientGroup.mk (x i)))⟩
  let code (c : C) (i : I) : Set.range (automorphismDisplacement ar) :=
    ⟨automorphismDisplacement ar (delta c i), ⟨delta c i, rfl⟩⟩
  have hseed (c : C) (i : I) :
      f c (automorphismDisplacement a (x i)) =
        (x i)⁻¹ * (code c i).val * a (x i) := by
    change f c ((x i)⁻¹ * a (x i)) =
      (x i)⁻¹ * ((delta c i : G)⁻¹ * a (delta c i : G)) * a (x i)
    have hc : f c (a (x i)) = a (f c (x i)) := DFunLike.congr_fun (hcomm c).eq (x i)
    have hd : f c (x i) = (delta c i : G) * x i := (div_mul_cancel _ _).symm
    rw [map_mul, map_inv, hc, hd, map_mul, mul_inv_rev]
    group
  have hi : Function.Injective code := by
    intro c d he
    have hlang (i : I) : f c (automorphismDisplacement a (x i)) =
        f d (automorphismDisplacement a (x i)) := by
      rw [hseed, hseed, congrFun he i]
    have hhom : (f c).toMonoidHom = (f d).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ ⟨⟨j, i⟩, rfl⟩
      let u := automorphismDisplacement a (x i)
      have hc : f c ((a ^ (j : ℕ)) u) = (a ^ (j : ℕ)) (f c u) :=
        DFunLike.congr_fun ((hcomm c).pow_right (j : ℕ)).eq u
      have hd : f d ((a ^ (j : ℕ)) u) = (a ^ (j : ℕ)) (f d u) :=
        DFunLike.congr_fun ((hcomm d).pow_right (j : ℕ)).eq u
      exact hc.trans ((congrArg (a ^ (j : ℕ)) (hlang i)).trans hd.symm)
    apply Subtype.ext
    apply Subtype.ext
    exact MulEquiv.ext (fun z => DFunLike.congr_fun hhom z)
  exact (Nat.card_le_card_of_injective code hi).trans_eq (Nat.card_fun ..)

end Erdos1160

/-- info: 'Erdos1160.card_automorphismDisplacement_range_mul_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_automorphismDisplacement_range_mul_fixed

/-- info: 'Erdos1160.card_frattini_kernel_centralizer_le_of_lang_orbit_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_kernel_centralizer_le_of_lang_orbit_generators
