module

public import Erdos1160.SemidirectExtensionSection
public import Erdos1160.GeneratorExtensionCount

/-!
# Extension counts over semidirect quotients
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct

private theorem lift_sum_inr {H I G : Type*} [Group G] (a : H → G) (b : I → G)
    (w : FreeGroup I) :
    FreeGroup.lift (Sum.elim a b) (FreeGroup.map Sum.inr w) = FreeGroup.lift b w :=
  FreeGroup.lift_unique ((FreeGroup.lift (Sum.elim a b)).comp (FreeGroup.map Sum.inr))
    (fun i => by simp [FreeGroup.lift_apply_of])

private theorem lift_hom_word {I G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (z : I → G) (w : FreeGroup I) : FreeGroup.lift (f ∘ z) w = f (FreeGroup.lift z w) :=
  (FreeGroup.lift_unique (f.comp (FreeGroup.lift z))
    (fun i => by simp [FreeGroup.lift_apply_of])).symm

private theorem section_eq_of_pointwise {N E Q : Type*} [Group N] [Group E] [Group Q]
    {S : GroupExtension N E Q} (s t : S.Section) (h : ∀ q, s q = t q) : s = t := by
  have he : s.toFun = t.toFun := funext h
  cases s
  cases t
  cases he
  rfl

/-- The normal-factor lift actions, complement generator actions and
complement-only transitions determine the extension. -/
theorem nonempty_mulEquiv_of_semidirect_extension_data {N E E' H T I : Type*}
    [Group N] [Group E] [Group E'] [Group H] [Group T] {φ : T →* MulAut H}
    {S : GroupExtension N E (H ⋊[φ] T)} {S' : GroupExtension N E' (H ⋊[φ] T)}
    (D : S.SemidirectSection) (D' : S'.SemidirectSection)
    (z : I → T) (word : T → FreeGroup I) (hw : ∀ t, FreeGroup.lift z (word t) = t)
    (l : I → E) (l' : I → E')
    (hl : ∀ i, S.rightHom (l i) = inr (z i)) (hl' : ∀ i, S'.rightHom (l' i) = inr (z i))
    (hv : ∀ t, D.complementLift t = FreeGroup.lift l (word t))
    (hv' : ∀ t, D'.complementLift t = FreeGroup.lift l' (word t))
    (ha : S.conjAct.comp D.normalLift = S'.conjAct.comp D'.normalLift)
    (ha' : ∀ i, S.conjAct (l i) = S'.conjAct (l' i))
    (hf : ∀ t i, D.toSection.kernelCoordinate (D.complementLift t * l i) =
      D'.toSection.kernelCoordinate (D'.complementLift t * l' i)) :
    Nonempty (E ≃* E') := by
  let Q := H ⋊[φ] T
  let q : H ⊕ I → Q := Sum.elim inl (inr ∘ z)
  let w (u : Q) : FreeGroup (H ⊕ I) :=
    FreeGroup.of (Sum.inl u.left) * FreeGroup.map Sum.inr (word u.right)
  have hq (u : Q) : FreeGroup.lift q (w u) = u := by
    simp only [w, q, map_mul, FreeGroup.lift_apply_of, Sum.elim_inl, lift_sum_inr,
      lift_hom_word, hw]
    exact inl_left_mul_inr_right u
  let a : H ⊕ I → E := Sum.elim D.normalLift l
  let a' : H ⊕ I → E' := Sum.elim D'.normalLift l'
  have haLift : ∀ i, S.rightHom (a i) = q i := by
    rintro (h | i)
    · exact D.normalLift_rightHom h
    · exact hl i
  have haLift' : ∀ i, S'.rightHom (a' i) = q i := by
    rintro (h | i)
    · exact D'.normalLift_rightHom h
    · exact hl' i
  have hacts : ∀ i, S.conjAct (a i) = S'.conjAct (a' i) := by
    rintro (h | i)
    · exact DFunLike.congr_fun ha h
    · exact ha' i
  have hsec : GroupExtension.sectionOfGeneratorLifts S q w hq a haLift = D.toSection := by
    apply section_eq_of_pointwise
    intro u
    change FreeGroup.lift a (w u) = D.normalLift u.left * D.complementLift u.right
    simp only [w, a, map_mul, FreeGroup.lift_apply_of, Sum.elim_inl, lift_sum_inr, hv]
  have hsec' : GroupExtension.sectionOfGeneratorLifts S' q w hq a' haLift' = D'.toSection := by
    apply section_eq_of_pointwise
    intro u
    change FreeGroup.lift a' (w u) = D'.normalLift u.left * D'.complementLift u.right
    simp only [w, a', map_mul, FreeGroup.lift_apply_of, Sum.elim_inl, lift_sum_inr, hv']
  apply GroupExtension.mulEquiv_of_same_generator_data S S' q w hq a a' haLift haLift' hacts
  rw [hsec, hsec']
  intro u i
  rcases i with h | i
  · exact (D.kernelCoordinate_mul_normalLift u h).trans (D'.kernelCoordinate_mul_normalLift u h).symm
  · change D.toSection.kernelCoordinate (D.toSection u * l i) =
      D'.toSection.kernelCoordinate (D'.toSection u * l' i)
    rw [D.kernelCoordinate_mul_complement_lift u (z i) _ (hl i),
      D'.kernelCoordinate_mul_complement_lift u (z i) _ (hl' i), D.section_inr, D'.section_inr,
      hf]
    exact DFunLike.congr_fun (DFunLike.congr_fun ha u.left) _

end Erdos1160

/-- info: 'Erdos1160.nonempty_mulEquiv_of_semidirect_extension_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonempty_mulEquiv_of_semidirect_extension_data
