module

public import Erdos1160.FrattiniLangOrbitCount

import Mathlib.Tactic.Group

/-!
# Frattini centralizers with fixed generators and rotation displacements

A centralizer is determined by one fixed offset for each fixed generator
and one displacement offset for each moving orbit seed.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- An automorphism commuting with the rotation and trivial on the Frattini
quotient is determined by its offsets on fixed seeds and Lang orbit seeds. -/
theorem card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators
    {G B I : Type*} [Group G] [Finite G] [Finite B] [Finite I]
    (a : MulAut G) (r : ℕ) (f : B → G) (x : I → G) (hf : ∀ i, a (f i) = f i)
    (hgen : closure (Set.range f ∪ Set.range (fun i : Fin r × I =>
      (a ^ (i.1 : ℕ)) (automorphismDisplacement a (x i.2)))) = ⊤) :
    Nat.card ((centralizer ({a} : Set (MulAut G))).subgroupOf (frattiniQuotientMulAut G).ker) ≤
      Nat.card {z : frattini G // a (z : G) = (z : G)} ^ Nat.card B *
        Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut G a))) ^ Nat.card I := by
  let H := (frattiniQuotientMulAut G).ker
  let C := (centralizer ({a} : Set (MulAut G))).subgroupOf H
  let ar := frattiniSubgroupAut G a
  let e (c : C) : MulAut G := (c.val : MulAut G)
  have hcomm (c : C) : Commute (e c) a :=
    mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp c.property)
  let delta (c : C) (y : G) : frattini G :=
    ⟨e c y / y, QuotientGroup.eq_iff_div_mem.mp
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp c.val.property) (QuotientGroup.mk y))⟩
  let U := {z : frattini G // a (z : G) = (z : G)}
  let R := Set.range (automorphismDisplacement ar)
  let code (c : C) : (B → U) × (I → R) :=
    (fun i => ⟨delta c (f i), by
      change a (e c (f i) / f i) = e c (f i) / f i
      have h : e c (a (f i)) = a (e c (f i)) := DFunLike.congr_fun (hcomm c).eq (f i)
      rw [map_div, ← h, hf]⟩,
      fun i => ⟨automorphismDisplacement ar (delta c (x i)), ⟨delta c (x i), rfl⟩⟩)
  have hdiff (c : C) (y : G) : (delta c y : G) * y = e c y := div_mul_cancel _ _
  have hseed (c : C) (i : I) :
      e c (automorphismDisplacement a (x i)) =
        (x i)⁻¹ * ((code c).2 i).val * a (x i) := by
    change e c ((x i)⁻¹ * a (x i)) =
      (x i)⁻¹ * ((delta c (x i) : G)⁻¹ * a (delta c (x i) : G)) * a (x i)
    have hc : e c (a (x i)) = a (e c (x i)) := DFunLike.congr_fun (hcomm c).eq (x i)
    rw [map_mul, map_inv, hc, ← hdiff c (x i), map_mul, mul_inv_rev]
    group
  have hi : Function.Injective code := by
    intro c d he
    have hfix (i : B) : e c (f i) = e d (f i) := by
      have hh : delta c (f i) = delta d (f i) :=
        congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
      rw [← hdiff c, ← hdiff d, hh]
    have hlang (i : I) : e c (automorphismDisplacement a (x i)) =
        e d (automorphismDisplacement a (x i)) := by
      rw [hseed, hseed, congrFun (congrArg Prod.snd he) i]
    have hhom : (e c).toMonoidHom = (e d).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ (⟨i, rfl⟩ | ⟨⟨j, i⟩, rfl⟩)
      · exact hfix i
      · let u := automorphismDisplacement a (x i)
        have hc : e c ((a ^ (j : ℕ)) u) = (a ^ (j : ℕ)) (e c u) :=
          DFunLike.congr_fun ((hcomm c).pow_right (j : ℕ)).eq u
        have hd : e d ((a ^ (j : ℕ)) u) = (a ^ (j : ℕ)) (e d u) :=
          DFunLike.congr_fun ((hcomm d).pow_right (j : ℕ)).eq u
        exact hc.trans ((congrArg (a ^ (j : ℕ)) (hlang i)).trans hd.symm)
    apply Subtype.ext
    apply Subtype.ext
    exact MulEquiv.ext (fun z => DFunLike.congr_fun hhom z)
  exact (Nat.card_le_card_of_injective code hi).trans_eq (by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun])

end Erdos1160

/-- info: 'Erdos1160.card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators
