module

public import Erdos1160.CentralTwoChosenLifts
public import Erdos1160.CentralTwoForwardCover
public import Erdos1160.ExponentTwoLayerChains
public import Erdos1160.GroupExtensionKernelCount

/-!
# Marked normalized cocycles for index-two descendants

An index-two relation descent gives a central extension of the marked
quotient. Normalizing along the images of the free generators identifies
the descendant kernel with the marked cocycle model.
-/

@[expose] public section

open CategoryTheory Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The relation kernel of a normalized binary cocycle with specified
generators and zero kernel coordinates. -/
def markedCentralTwoKernel {I : Type*} {Q : Type} [Group Q] [Finite Q] (g : I → Q)
    (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c) : Subgroup (FreeGroup I) :=
  let H := centralTwoModel c hc
  let f : FreeGroup I →* H := FreeGroup.lift (fun i => (g i, 0))
  f.ker

private theorem marked_zero_cocycle_ker {I : Type*} {Q : Type} [Group Q] [Finite Q]
    (g : I → Q) (hc : IsCentralTwoCocycle (0 : Q → Q → ZMod 2)) :
    markedCentralTwoKernel g 0 hc = (FreeGroup.lift g).ker := by
  let H := centralTwoModel 0 hc
  let φ : Q →* H := MonoidHom.mk' (fun x => (x, 0)) (fun a b => by
    change (a * b, (0 : ZMod 2)) = centralTwoProduct (0 : Q → Q → ZMod 2) (a, 0) (b, 0)
    simp [centralTwoProduct])
  let f := FreeGroup.lift g
  let g' : FreeGroup I →* H := FreeGroup.lift (fun i => (g i, 0))
  have hφ : Function.Injective φ := fun _ _ h => congrArg Prod.fst h
  have hmark : g' = φ.comp f := by
    apply FreeGroup.ext_hom
    intro i
    rw [show g' (FreeGroup.of i) = ((g i, (0 : ZMod 2)) : H) from FreeGroup.lift_apply_of,
      MonoidHom.comp_apply]
    change (g i, (0 : ZMod 2)) = (f (FreeGroup.of i), 0)
    rw [show f (FreeGroup.of i) = g i from FreeGroup.lift_apply_of]
  change g'.ker = f.ker
  rw [hmark, MonoidHom.ker_comp_of_injective f φ hφ]

/-- A marked index-two child is the kernel of the associated normalized
binary factor set with its standard zero-coordinate generator lifts. -/
theorem marked_index_two_child_has_normalized_cocycle {I : Type*} {Q : Type} [Group Q] [Finite Q]
    (w : CentralTwoGeneratorWords Q I) (M : ExponentTwoLayerChild (FreeGroup.lift w.generator).ker 1) :
    ∃ (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c), w.ColumnsNormalized c ∧ c ≠ 0 ∧
      M.1.1 = markedCentralTwoKernel w.generator c hc := by
  classical
  let F := FreeGroup I
  let q : F →* Q := FreeGroup.lift w.generator
  let R := q.ker
  let K : Subgroup F := M.1.1
  let : K.Normal := exponentTwoIntermediate_normal R M.1
  let E := F ⧸ K
  let π : F →* E := QuotientGroup.mk' K
  let f : E →* Q := QuotientGroup.lift K q M.1.2.2
  have hq : Function.Surjective q := by
    intro a
    refine ⟨((w.word a).map FreeGroup.of).prod, ?_⟩
    have hgen : (q : F → Q) ∘ FreeGroup.of = w.generator :=
      funext fun _ => FreeGroup.lift_apply_of
    rw [map_list_prod, List.map_map, hgen, w.prod_word]
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := hq a
    exact ⟨π x, hx⟩
  let C := R.map π
  have hC : C = f.ker := by
    ext y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    constructor
    · rintro ⟨z, hz, heq⟩
      rw [← heq]
      exact hz
    · intro hy
      exact ⟨x, hy, rfl⟩
  have hCcard : Nat.card C = 2 := by
    have h := relIndex_ker R π
    rw [show π.ker = K from QuotientGroup.ker_mk' K] at h
    exact h.symm.trans M.2
  have hcentral : C ≤ center E := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K y
    have h : π ⁅x, z⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr <|
      M.1.2.1 (mem_sup_left (commutator_mem_commutator hx (mem_top z)))
    rw [map_commutatorElement] at h
    exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let i : CentralTwo ≃* C := mulEquivOfPrimeCardEq
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)) hCcard
  let S : GroupExtension CentralTwo E Q :=
    { inl := C.subtype.comp i.toMonoidHom
      rightHom := f
      inl_injective := Subtype.val_injective.comp i.injective
      range_inl_eq_ker_rightHom := by
        rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr i.surjective, Subgroup.map_top, range_subtype, hC]
      rightHom_surjective := hf }
  have hS : S.inl.range ≤ center E := by
    rw [S.range_inl_eq_ker_rightHom]
    exact hC ▸ hcentral
  obtain ⟨c, hc, hnorm, e, _, he⟩ := w.exists_normalized_coordinates_of_chosen_lifts S hS
    (fun a => π (FreeGroup.of a)) (fun _ => FreeGroup.lift_apply_of)
  let H := centralTwoModel c hc
  let g : FreeGroup I →* H := FreeGroup.lift (fun a => (w.generator a, 0))
  let e' : H ≃* E := e
  have hmark : e'.toMonoidHom.comp g = π := by
    apply FreeGroup.ext_hom
    intro a
    exact (congrArg e' (show g (FreeGroup.of a) = ((w.generator a, 0) : H) from FreeGroup.lift_apply_of)).trans
      (he a)
  have hker : K = g.ker := by
    calc
      K = π.ker := (QuotientGroup.ker_mk' K).symm
      _ = (e'.toMonoidHom.comp g).ker := by rw [hmark]
      _ = g.ker := MonoidHom.ker_comp_of_injective g e'.toMonoidHom e'.injective
  refine ⟨c, hc, hnorm, ?_, hker⟩
  intro hz
  subst c
  have hkq : K = q.ker := hker.trans (marked_zero_cocycle_ker w.generator hc)
  have hi : K.relIndex R = 2 := M.2
  rw [hkq, show q.ker = R from rfl, relIndex_self] at hi
  omega

end Erdos1160

/-- info: 'Erdos1160.marked_index_two_child_has_normalized_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.marked_index_two_child_has_normalized_cocycle
