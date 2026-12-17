module

public import Erdos1160.PrimeExtensionRelatorCode
public import Erdos1160.SemidirectExtensionCount
public import Erdos1160.SemidirectGeneratorLifts

/-!
# Relator data for semidirect quotients

The lift of the normal factor is homomorphic. The corrections to a section
are determined by the restricted extension over the complement and its
marked generator lifts.
-/

@[expose] public section

open SemidirectProduct

namespace GroupExtension

variable {N E E' H B : Type*} [Group N] [Group E] [Group E'] [Group H] [Group B]
variable {φ : B →* MulAut H}
variable {S : GroupExtension N E (H ⋊[φ] B)} {T : GroupExtension N E' (H ⋊[φ] B)}

/-- The preimage of the complement of a semidirect quotient. -/
abbrev complementPreimage (S : GroupExtension N E (H ⋊[φ] B)) : Subgroup E :=
  (inr (φ := φ)).range.comap S.rightHom

/-- The image of the complement preimage is reconstructed from its complement coordinate. -/
theorem complementPreimage_rightHom_eq_inr (S : GroupExtension N E (H ⋊[φ] B))
    (x : S.complementPreimage) : S.rightHom x = inr (SemidirectProduct.rightHom (S.rightHom x)) := by
  obtain ⟨b, hb⟩ := x.property
  rw [← show inr (φ := φ) b = S.rightHom x from hb, rightHom_inr]

/-- Restrict an extension over a semidirect product to its complement. -/
def complementExtension (S : GroupExtension N E (H ⋊[φ] B)) :
    GroupExtension N S.complementPreimage B := by
  let i := S.inl.codRestrict S.complementPreimage (fun n => by
    change S.rightHom (S.inl n) ∈ (inr (φ := φ)).range
    rw [S.rightHom_inl]
    exact (inr (φ := φ)).range.one_mem)
  let f := SemidirectProduct.rightHom.comp (S.rightHom.comp S.complementPreimage.subtype)
  refine ⟨i, f, fun _ _ h => S.inl_injective (congrArg Subtype.val h), ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨n, rfl⟩
      change SemidirectProduct.rightHom (S.rightHom (S.inl n)) = 1
      rw [S.rightHom_inl, map_one]
    · intro hx
      change SemidirectProduct.rightHom (S.rightHom x) = 1 at hx
      have hm : (x : E) ∈ S.rightHom.ker := by
        rw [MonoidHom.mem_ker, complementPreimage_rightHom_eq_inr S x, hx, map_one]
      rw [← S.range_inl_eq_ker_rightHom, MonoidHom.mem_range] at hm
      obtain ⟨n, hn⟩ := hm
      exact ⟨n, Subtype.ext hn⟩
  · intro b
    obtain ⟨x, hx⟩ := S.rightHom_surjective (inr b)
    refine ⟨⟨x, ⟨b, hx.symm⟩⟩, ?_⟩
    change SemidirectProduct.rightHom (S.rightHom x) = b
    rw [hx, rightHom_inr]

private theorem complementExtension_conjAct (x : S.complementPreimage) :
    S.complementExtension.conjAct x = S.conjAct x := by
  ext n
  apply S.inl_injective
  rw [S.inl_conjAct_comm]
  exact congrArg Subtype.val (S.complementExtension.inl_conjAct_comm (e := x) (n := n))

namespace SemidirectSection

/-- Regard a lift of a complement element in the corresponding preimage subgroup. -/
def complementElement (D : S.SemidirectSection) (b : B) : S.complementPreimage :=
  ⟨D.complementLift b, ⟨b, (D.complementLift_rightHom b).symm⟩⟩

@[simp]
theorem complementExtension_rightHom_complementElement (D : S.SemidirectSection) (b : B) :
    S.complementExtension.rightHom (D.complementElement b) = b := by
  change SemidirectProduct.rightHom (S.rightHom (D.complementLift b)) = b
  rw [D.complementLift_rightHom, rightHom_inr]

private theorem inl_transition (D : S.SemidirectSection) (t b : B)
    (x : S.complementPreimage) (hx : S.complementExtension.rightHom x = b) :
    S.complementExtension.inl (D.toSection.kernelCoordinate (D.complementLift t * (x : E))) =
      D.complementElement t * x * (D.complementElement (t * b))⁻¹ := by
  apply Subtype.ext
  have hπ : S.rightHom (D.complementLift t * (x : E)) = inr (t * b) := by
    rw [map_mul, D.complementLift_rightHom, complementPreimage_rightHom_eq_inr S x]
    change SemidirectProduct.rightHom (S.rightHom x) = b at hx
    rw [hx, map_mul]
  change S.inl (Function.invFun S.inl (D.complementLift t * (x : E) *
    (D.toSection (S.rightHom (D.complementLift t * (x : E))))⁻¹)) = _
  rw [hπ, D.section_inr]
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    map_mul S.rightHom, hπ, map_inv, D.complementLift_rightHom, mul_inv_cancel]

open Erdos1160.PrimePresentation

/-- The power and commutator defects of the chosen complement lifts. -/
noncomputable def complementRelatorCode {u : ℕ} {t : TriangularTuple 2 u B}
    (c : PrimeRelatorWords t) (D : S.SemidirectSection) : ExtensionRelatorCode N u :=
  extensionRelatorCode c S.complementExtension (D.complementElement ∘ t.generator)

private theorem map_free_word {I F F' : Type*} [Group F] [Group F'] (f : F →* F')
    (x : I → F) (y : I → F') (h : ∀ i, f (x i) = y i) (w : FreeGroup I) :
    f (FreeGroup.lift x w) = FreeGroup.lift y w :=
  FreeGroup.lift_unique (f.comp (FreeGroup.lift x)) (fun i => by
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using h i)

/-- A normal-factor action, the actions of the marked complement lifts, and their
power and commutator defects determine the extension group. -/
theorem nonempty_mulEquiv_of_complementRelatorCode [Finite E] [Finite E']
    {u : ℕ} (hB : Nat.card B = 2 ^ u) {t : TriangularTuple 2 u B} (c : PrimeRelatorWords t)
    (D : S.SemidirectSection) (D' : T.SemidirectSection)
    (hH : S.conjAct.comp D.normalLift = T.conjAct.comp D'.normalLift)
    (ha : ∀ j, S.conjAct (D.complementLift (t.generator j)) =
      T.conjAct (D'.complementLift (t.generator j)))
    (hc : D.complementRelatorCode c = D'.complementRelatorCode c) : Nonempty (E ≃* E') := by
  classical
  let z := t.generator
  let x := D.complementElement ∘ z
  let y := D'.complementElement ∘ z
  have hx (j : Fin u) : S.complementExtension.rightHom (x j) = z j :=
    D.complementExtension_rightHom_complementElement (z j)
  have hy (j : Fin u) : T.complementExtension.rightHom (y j) = z j :=
    D'.complementExtension_rightHom_complementElement (z j)
  have ha' (j : Fin u) : S.complementExtension.conjAct (x j) =
      T.complementExtension.conjAct (y j) := by
    rw [complementExtension_conjAct, complementExtension_conjAct]
    exact ha j
  obtain ⟨e, he⟩ := extension_equiv_of_eq_relatorCode_with_lifts (by decide : 0 < 2)
    hB c S.complementExtension T.complementExtension x y hx hy ha' hc
  have hgen : Function.Surjective (FreeGroup.lift z) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr t.span_eq_top
  let w (b : B) := if b = 1 then 1 else Function.surjInv hgen b
  have hw (b : B) : FreeGroup.lift z (w b) = b := by
    by_cases h : b = 1
    · subst b
      simp [w]
    · change FreeGroup.lift z (if b = 1 then 1 else Function.surjInv hgen b) = b
      rw [ite_eq_right h]
      exact Function.surjInv_eq hgen b
  have hw1 : w 1 = 1 := by simp [w]
  let l := D.complementLift ∘ z
  let l' := D'.complementLift ∘ z
  let A := S.semidirectSectionOfGeneratorLifts D.normalLift D.normalLift_rightHom
    z w hw hw1 l (fun j => D.complementLift_rightHom (z j)) (fun j => D.commute (z j))
  let A' := T.semidirectSectionOfGeneratorLifts D'.normalLift D'.normalLift_rightHom
    z w hw hw1 l' (fun j => D'.complementLift_rightHom (z j)) (fun j => D'.commute (z j))
  have hv (b : B) : A.complementElement b = FreeGroup.lift x (w b) := by
    apply Subtype.ext
    exact (map_free_word S.complementPreimage.subtype x l (fun _ => rfl) (w b)).symm
  have hv' (b : B) : A'.complementElement b = FreeGroup.lift y (w b) := by
    apply Subtype.ext
    exact (map_free_word T.complementPreimage.subtype y l' (fun _ => rfl) (w b)).symm
  have he' (b : B) : e.toMulEquiv (A.complementElement b) = A'.complementElement b := by
    rw [hv, hv']
    exact map_free_word e.toMulEquiv.toMonoidHom x y he (w b)
  apply Erdos1160.nonempty_mulEquiv_of_semidirect_extension_data A A' z w hw l l'
    (fun j => D.complementLift_rightHom (z j)) (fun j => D'.complementLift_rightHom (z j))
    (fun _ => rfl) (fun _ => rfl) hH ha
  intro b j
  apply T.complementExtension.inl_injective
  have h1 := congrArg e.toMulEquiv (A.inl_transition b (z j) (x j) (hx j))
  have h2 := A'.inl_transition b (z j) (y j) (hy j)
  change e.toMulEquiv (S.complementExtension.inl
    (A.toSection.kernelCoordinate (A.complementLift b * l j))) = _ at h1
  change T.complementExtension.inl
    (A'.toSection.kernelCoordinate (A'.complementLift b * l' j)) = _ at h2
  rw [show e.toMulEquiv (S.complementExtension.inl _) = T.complementExtension.inl _ from
    e.map_inl _, map_mul, map_mul, map_inv, he' b, he j, he' (b * z j)] at h1
  exact h1.trans h2.symm

end SemidirectSection

end GroupExtension
