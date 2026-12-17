module

public import Erdos1160.ExponentTwoGaneaFiniteIndex

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- The quotient of a normal subgroup by its commutators with the ambient group and its squares. -/
abbrev ExponentTwoLayerQuotient (R : Subgroup G) [R.Normal] :=
  R ⧸ (exponentTwoLayer R).subgroupOf R

instance (R : Subgroup G) [R.Normal] : CommGroup (ExponentTwoLayerQuotient R) where
  __ := (inferInstance : Group (ExponentTwoLayerQuotient R))
  mul_comm := by
    intro a b
    let C := (exponentTwoLayer R).subgroupOf R
    let q := QuotientGroup.mk' C
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective C a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective C b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    change ⁅q a, q b⁆ = 1
    rw [← map_commutatorElement]
    change ⁅a, b⁆ ∈ q.ker
    rw [show q.ker = C from QuotientGroup.ker_mk' C]
    change ⁅(a : G), (b : G)⁆ ∈ exponentTwoLayer R
    exact mem_sup_left (commutator_mem_commutator a.property (mem_top (b : G)))

theorem exponentTwoLayerQuotient_sq (R : Subgroup G) [R.Normal] (a : ExponentTwoLayerQuotient R) :
    a ^ 2 = 1 := by
  let C := (exponentTwoLayer R).subgroupOf R
  let q := QuotientGroup.mk' C
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective C a
  change q a ^ 2 = 1
  rw [← map_pow]
  change a ^ 2 ∈ q.ker
  rw [show q.ker = C from QuotientGroup.ker_mk' C]
  exact square_mem_exponentTwoLayer a.property

/-- The vector space over `ZMod 2` associated with the subgroup layer. -/
abbrev ExponentTwoLayerSpace (R : Subgroup G) [R.Normal] :=
  Additive (ExponentTwoLayerQuotient R)

instance (R : Subgroup G) [R.Normal] : Module (ZMod 2) (ExponentTwoLayerSpace R) :=
  AddCommGroup.zmodModule fun a => exponentTwoLayerQuotient_sq R a.toMul

theorem finite_exponentTwoLayerSpace (R : Subgroup G) [R.Normal] [Group.FG R] :
    Finite (ExponentTwoLayerSpace R) := by
  let _ : Group.FG (ExponentTwoLayerQuotient R) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective ((exponentTwoLayer R).subgroupOf R))
  exact CommGroup.finite_of_fg_isMulTorsion (ExponentTwoLayerQuotient R) fun a =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, exponentTwoLayerQuotient_sq R a⟩

/-- Every subgroup between a normal subgroup and its commutators and squares is normal. -/
theorem exponentTwoIntermediate_normal (R : Subgroup G) (N : Set.Icc (exponentTwoLayer R) R) :
    N.1.Normal := by
  apply commutator_top_right_le_iff.mp
  exact (commutator_mono N.2.2 le_rfl).trans (le_sup_left.trans N.2.1)

/-- The correspondence sends an intermediate subgroup to its image in the layer quotient. -/
def exponentTwoIntermediateSubgroupIso (R : Subgroup G) [R.Normal] :
    Set.Icc (exponentTwoLayer R) R ≃o Subgroup (ExponentTwoLayerQuotient R) := by
  let C := (exponentTwoLayer R).subgroupOf R
  let e : Set.Icc (exponentTwoLayer R) R ≃o Set.Ici C :=
    { toFun := fun N => ⟨N.1.subgroupOf R, fun _ ha => N.2.1 ha⟩
      invFun := fun S => ⟨S.1.map R.subtype,
        ⟨fun x hx => ⟨⟨x, exponentTwoLayer_le R hx⟩, S.2 hx, rfl⟩, map_subtype_le _⟩⟩
      left_inv := fun N => Subtype.ext (map_subgroupOf_eq_of_le N.2.2)
      right_inv := fun S => Subtype.ext (comap_map_eq_self_of_injective R.subtype_injective _)
      map_rel_iff' := by
        intro N N'
        constructor
        · intro h a ha
          exact h (show (⟨a, N.2.2 ha⟩ : R) ∈ N.1.subgroupOf R from ha)
        · exact comap_mono }
  exact e.trans (QuotientGroup.comapMk'OrderIso C).symm

/-- Intermediate subgroups correspond to the subspaces of the layer quotient. -/
def exponentTwoIntermediateSubmoduleIso (R : Subgroup G) [R.Normal] :
    Set.Icc (exponentTwoLayer R) R ≃o Submodule (ZMod 2) (ExponentTwoLayerSpace R) :=
  (exponentTwoIntermediateSubgroupIso R).trans
    (Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule 2))

/-- The relative index of an intermediate subgroup is two to the codimension of its image. -/
theorem exponentTwoIntermediate_relIndex (R : Subgroup G) [R.Normal] [Group.FG R]
    (N : Set.Icc (exponentTwoLayer R) R) :
    N.1.relIndex R = 2 ^ Module.finrank (ZMod 2)
      (ExponentTwoLayerSpace R ⧸ exponentTwoIntermediateSubmoduleIso R N) := by
  let C := (exponentTwoLayer R).subgroupOf R
  let q := QuotientGroup.mk' C
  let S := N.1.subgroupOf R
  let W := S.map q
  let V := ExponentTwoLayerSpace R
  let T := exponentTwoIntermediateSubmoduleIso R N
  have hCW : C ≤ S := fun _ ha => N.2.1 ha
  have hindex : W.index = S.index := by
    calc
      W.index = W.relIndex ((⊤ : Subgroup R).map q) := by
        rw [map_top_of_surjective q (QuotientGroup.mk'_surjective C), relIndex_top_right]
      _ = S.index := by
        rw [relIndex_map_map, show q.ker = C from QuotientGroup.ker_mk' C,
          sup_eq_left.mpr hCW, sup_eq_left.mpr le_top, relIndex_top_right]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := finite_exponentTwoLayerSpace R
  let _ : Finite (V ⧸ T) := Finite.of_surjective T.mkQ (Submodule.mkQ_surjective T)
  let _ : Module.Finite (ZMod 2) (V ⧸ T) := Module.Finite.of_finite
  calc
    N.1.relIndex R = W.index := hindex.symm
    _ = Nat.card (V ⧸ T) := rfl
    _ = 2 ^ Module.finrank (ZMod 2) (V ⧸ T) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- The number of descents of index `2 ^ r` is the number of subspaces of codimension `r`. -/
theorem card_exponentTwoIntermediate_relIndex (R : Subgroup G) [R.Normal] [Group.FG R] (r : ℕ) :
    Nat.card {N : Set.Icc (exponentTwoLayer R) R // N.1.relIndex R = 2 ^ r} =
      Nat.card {W : Submodule (ZMod 2) (ExponentTwoLayerSpace R) //
        Module.finrank (ZMod 2) (ExponentTwoLayerSpace R ⧸ W) = r} := by
  apply Nat.card_congr ((exponentTwoIntermediateSubmoduleIso R).toEquiv.subtypeEquiv _)
  intro N
  rw [exponentTwoIntermediate_relIndex]
  exact ⟨fun h => Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) h, congrArg (2 ^ ·)⟩

end Erdos1160

/-- info: 'Erdos1160.card_exponentTwoIntermediate_relIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoIntermediate_relIndex
