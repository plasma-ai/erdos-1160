module

public import Erdos1160.AbelianExtensionTransfer
public import Erdos1160.InnerAutomorphismQuotient
import all Erdos1160.NonabelianExtensionTransfer
import all Erdos1160.RankFiveNonabelianFrattiniCount

/-!
# Extension transfer with a prescribed outer action

A marked restriction to a subgroup of index coprime to the kernel order,
together with the outer action of the quotient, determines the extension.
-/

@[expose] public section

namespace GroupExtension

variable {N E E' Q : Type*} [Group N] [Group E] [Group E'] [Group Q]

/-- Two marked extensions with the same outer action are equivalent if their
restrictions to a subgroup of index coprime to the kernel order are equivalent. -/
theorem equiv_of_same_outer_action_of_equiv_restrict [Finite N] [Finite Q]
    {S : GroupExtension N E Q} {T : GroupExtension N E' Q}
    (φ : Q →* (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))
    (hS : ∀ x, φ (S.rightHom x) =
      QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range (S.conjAct x))
    (hT : ∀ x, φ (T.rightHom x) =
      QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range (T.conjAct x))
    (P : Subgroup Q) (hIndex : (Nat.card N).Coprime P.index)
    (e : (S.restrict P).Equiv (T.restrict P)) : Nonempty (S.Equiv T) := by
  classical
  let s := S.normalizedSection
  let sOn (q : P) : P.comap S.rightHom := ⟨s q, by
    change S.rightHom (s q) ∈ P
    rw [s.rightHom_section]
    exact q.property⟩
  have hlift (q : Q) : ∃ y : E', T.rightHom y = q ∧ T.conjAct y = S.conjAct (s q) := by
    have houter : QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range (S.conjAct (s q)) =
        QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range (T.conjAct (T.normalizedSection q)) := by
      rw [← hS, ← hT, s.rightHom_section, T.normalizedSection.rightHom_section]
    obtain ⟨y, hy, hact⟩ := Erdos1160.exists_lift_with_outer_action
      T (T.normalizedSection q) (S.conjAct (s q)) houter
    exact ⟨y, hy.trans (T.normalizedSection.rightHom_section q), hact⟩
  choose y hy hact using hlift
  let t : T.Section :=
    { toFun := fun q => if hq : q ∈ P then (e (sOn ⟨q, hq⟩) : E') else y q
      rightInverse_rightHom := fun q => by
        change T.rightHom (if hq : q ∈ P then (e (sOn ⟨q, hq⟩) : E') else y q) = q
        by_cases hq : q ∈ P
        · rw [dite_eq_left hq, ← restrict_rightHom_coe T P, e.rightHom_map,
            restrict_rightHom_coe S P]
          exact s.rightHom_section q
        · rw [dite_eq_right hq, hy] }
  have htOn (q : P) : t q = (e (sOn q) : E') := by
    change (if hq : (q : Q) ∈ P then (e (sOn ⟨q, hq⟩) : E') else y q) = _
    rw [dite_eq_left q.property]
  have hs : s 1 = 1 := S.normalizedSection_one
  have ht : t 1 = 1 := by
    have h : sOn (1 : P) = 1 := Subtype.ext hs
    simpa [h] using htOn (1 : P)
  refine Section.equiv_of_same_data_on_subgroup s t hs ht ?_ P hIndex ?_
  · intro q
    by_cases hq : q ∈ P
    · rw [htOn ⟨q, hq⟩]
      apply MulEquiv.ext
      intro n
      apply T.inl_injective
      rw [T.inl_conjAct_comm]
      have h : (S.restrict P).inl (S.conjAct (s q) n) =
          sOn ⟨q, hq⟩ * (S.restrict P).inl n * (sOn ⟨q, hq⟩)⁻¹ :=
        Subtype.ext S.inl_conjAct_comm
      have he := congrArg (fun x => (e x : E')) h
      simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, e.map_inl,
        restrict_inl_coe] using he
    · change S.conjAct (s q) = T.conjAct (if h : q ∈ P then (e (sOn ⟨q, h⟩) : E') else y q)
      rw [dite_eq_right hq, hact]
  · intro q r hq hr
    apply T.inl_injective
    apply mul_right_cancel (b := t (q * r))
    rw [Section.factorSet_mul_lift t]
    have h : (S.restrict P).inl (s.factorSet q r) * sOn (⟨q, hq⟩ * ⟨r, hr⟩) =
        sOn ⟨q, hq⟩ * sOn ⟨r, hr⟩ := Subtype.ext (Section.factorSet_mul_lift s q r)
    have he := congrArg (fun x => (e x : E')) h
    simpa only [map_mul, Subgroup.coe_mul, e.map_inl, restrict_inl_coe, ← htOn] using he

end GroupExtension

/-- info: 'GroupExtension.equiv_of_same_outer_action_of_equiv_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.equiv_of_same_outer_action_of_equiv_restrict

namespace Erdos1160

/-- With a fixed marked restriction to a subgroup of coprime index, the outer
action alone distinguishes the classes of extension groups. -/
theorem gWith_extension_le_of_fixed_restrict_and_outer_actions
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    (P : Subgroup Q) (hIndex : (Nat.card N).Coprime P.index)
    {E₀ : Type*} [Group E₀] (R : GroupExtension N E₀ P)
    (A : Set (Q →* (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))) :
    gWith (fun E => ∃ (S : GroupExtension N E Q)
      (φ : Q →* (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)),
      Nonempty ((S.restrict P).Equiv R) ∧ φ ∈ A ∧ ∀ x,
        φ (S.rightHom x) = QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range (S.conjAct x))
      (Nat.card N * Nat.card Q) ≤ Nat.card A := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite A := Finite.of_injective
    (fun f : A => (f.val : Q → (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let C (E : FiniteGrp.{0}) := ∃ (S : GroupExtension N E Q)
    (φ : Q →* (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)),
    Nonempty ((S.restrict P).Equiv R) ∧ φ ∈ A ∧ ∀ x,
      φ (S.rightHom x) = QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range (S.conjAct x)
  let X := classesWith C (Nat.card N * Nat.card Q)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, C E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hC⟩, hcls⟩ := x.property
    exact ⟨E, hC, hcls⟩
  choose E hE hcls using hrep
  choose S φ hrestrict hA haction using hE
  let code (x : X) : A := ⟨φ x, hA x⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have hφ : φ x = φ y := congrArg (fun a : A => a.val) hxy
    obtain ⟨ex⟩ := hrestrict x
    obtain ⟨ey⟩ := hrestrict y
    have hy := haction y
    rw [← hφ] at hy
    obtain ⟨e⟩ := GroupExtension.equiv_of_same_outer_action_of_equiv_restrict
      (φ x) (haction x) hy P hIndex (ex.trans ey.symm)
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr ⟨e.toMulEquiv⟩).trans (hcls y)))
  exact Nat.card_le_card_of_injective code hinj

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_le_of_fixed_restrict_and_outer_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_fixed_restrict_and_outer_actions
