module

public import Erdos1160.HallCosetTransition
public import Erdos1160.NormalizedSectionGeneratorCount

import all Erdos1160.GeneratorExtensionCount
import Erdos1160.RelativeHallWordSection

/-!
# Extension counts with sections equivariant on both sides
-/

@[expose] public section

namespace Erdos1160

/-- A section equivariant under a subgroup lift on both sides requires
transitions only for the remaining generators at the right coset representatives. -/
theorem gWith_extension_relativeHall_le_of_biequivariantSection
    (N Q J I : Type) [Group N] [Finite N] [Group Q] [Finite Q] [Finite I]
    (H : Subgroup Q) (z : J → H) (q : I → Q)
    (hq : Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤)
    (A : ((H →* MulAut N) × (I → MulAut N)) → Prop)
    (hA : ∀ E : FiniteGrp.{0}, Nonempty (_root_.GroupExtension N E Q) →
      ∃ (S : _root_.GroupExtension N E Q) (α : H →* E) (l : I → E) (s : S.Section),
        (∀ h, S.rightHom (α h) = h.val) ∧ (∀ i, S.rightHom (l i) = q i) ∧ s 1 = 1 ∧
        (∀ (h : H) (x : Q), s (h.val * x) = α h * s x) ∧
        (∀ (h : H) (x : Q), s (x * h.val) = s x * α h) ∧
        A (S.conjAct.comp α, fun i => S.conjAct (l i))) :
    gWith (fun E => Nonempty (_root_.GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card {f // A f} * Nat.card N ^ (H.index * Nat.card I) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* MulAut N) :=
    Finite.of_injective (fun f : H →* MulAut N => (f : H → MulAut N)) DFunLike.coe_injective
  let X := classesWith (fun E => Nonempty (_root_.GroupExtension N E Q)) (Nat.card N * Nat.card Q)
  let C := Quotient (QuotientGroup.rightRel H)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (_root_.GroupExtension N E Q) ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hE⟩, hcls⟩ := x.property
    exact ⟨E, hE, hcls⟩
  choose E hE hcls using hrep
  choose S α l s hα hl hs₁ hleft hright hAllowed using fun x : X => hA (E x) (hE x)
  let a (x : X) : J ⊕ I → E x := Sum.elim (α x ∘ z) (l x)
  have ha (x : X) (i : J ⊕ I) : (S x).rightHom (a x i) = Sum.elim (H.subtype ∘ z) q i := by
    rcases i with j | i
    · exact hα x (z j)
    · exact hl x i
  let code (x : X) : {f // A f} × (C → I → N) :=
    (⟨((S x).conjAct.comp (α x), fun i => (S x).conjAct (l x i)), hAllowed x⟩,
      fun c i => (s x).kernelCoordinate (s x (hallRightCosetRep H c) * l x i))
  have hinj : Function.Injective code := by
    intro x y hxy
    have hact := congrArg (fun e : {f // A f} × (C → I → N) => e.1.val) hxy
    have hHall := congrArg Prod.fst hact
    have hHallAct (h : H) : (S x).conjAct (α x h) = (S y).conjAct (α y h) :=
      DFunLike.congr_fun hHall h
    have hSameAct (i : J ⊕ I) : (S x).conjAct (a x i) = (S y).conjAct (a y i) := by
      rcases i with j | i
      · exact hHallAct (z j)
      · exact congrFun (congrArg Prod.snd hact) i
    have hDefect (u : Q) (i : J ⊕ I) :
        (s x).kernelCoordinate (s x u * a x i) =
          (s y).kernelCoordinate (s y u * a y i) := by
      rcases i with j | i
      · change (s x).kernelCoordinate (s x u * α x (z j)) =
          (s y).kernelCoordinate (s y u * α y (z j))
        rw [← hright x (z j) u, ← hright y (z j) u,
          GroupExtension.kernelCoordinate_section, GroupExtension.kernelCoordinate_section]
      · change (s x).kernelCoordinate (s x u * l x i) =
          (s y).kernelCoordinate (s y u * l y i)
        let c : C := Quotient.mk'' u
        let h := hallRightCosetLeft H u
        have hu : h.val * hallRightCosetRep H c = u := hallRightCosetLeft_mul_rep H u
        have hC : (s x).kernelCoordinate (s x (hallRightCosetRep H c) * l x i) =
            (s y).kernelCoordinate (s y (hallRightCosetRep H c) * l y i) :=
          congrFun (congrFun (congrArg Prod.snd hxy) c) i
        rw [← hu, (s x).kernelCoordinate_mul_lift_left_coset H (α x) (hα x) (hleft x),
          (s y).kernelCoordinate_mul_lift_left_coset H (α y) (hα y) (hleft y), hHallAct h, hC]
    have he := GroupExtension.mulEquiv_of_same_normalized_generator_data (S x) (S y)
      (Sum.elim (H.subtype ∘ z) q) hq (s x) (s y) (hs₁ x) (hs₁ y)
      (a x) (a y) (ha x) (ha y) hSameAct hDefect
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y)))
  have hcardC : Nat.card C = H.index :=
    (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)).trans H.index_eq_card.symm
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ({f // A f} × (C → I → N)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_mul, hcardC,
        mul_comm (Nat.card I) H.index]

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_relativeHall_le_of_biequivariantSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_relativeHall_le_of_biequivariantSection
