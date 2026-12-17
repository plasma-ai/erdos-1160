module

public import Erdos1160.CoprimeSubgroupLift
public import Erdos1160.HallCosetTransition
public import Erdos1160.RelativeHallWordSection

import Erdos1160.GeneratorExtensionCount
import Erdos1160.NormalizerSylowTwo
import Mathlib.Basic.Finite.Sum

/-!
# Extension counts using transitions on subgroup cosets
-/

@[expose] public section

namespace Erdos1160

/-- The actions of the subgroup lift and the remaining generator lifts,
together with one transition for each right coset and each generator,
determine the extension. -/
theorem gWith_extension_relativeHall_generator_actions_le
    (N Q J I : Type) [Group N] [Finite N] [Group Q] [Finite Q] [Finite J] [Finite I]
    (H : Subgroup Q) (z : J → H) (q : I → Q) (hz : Subgroup.closure (Set.range z) = ⊤)
    (hq : Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤)
    (A : ((H →* MulAut N) × (I → MulAut N)) → Prop) :
    gWith (fun E => ∃ S : _root_.GroupExtension N E Q, ∃ (α : H →* E) (l : I → E),
      (∀ h, S.rightHom (α h) = h.val) ∧ (∀ i, S.rightHom (l i) = q i) ∧
        A (S.conjAct.comp α, fun i => S.conjAct (l i))) (Nat.card N * Nat.card Q) ≤
      Nat.card {f // A f} * Nat.card N ^ (H.index * (Nat.card J + Nat.card I)) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* MulAut N) :=
    Finite.of_injective (fun f : H →* MulAut N => (f : H → MulAut N)) DFunLike.coe_injective
  let P (E : FiniteGrp.{0}) := ∃ S : _root_.GroupExtension N E Q, ∃ (α : H →* E) (l : I → E),
    (∀ h, S.rightHom (α h) = h.val) ∧ (∀ i, S.rightHom (l i) = q i) ∧
      A (S.conjAct.comp α, fun i => S.conjAct (l i))
  let X := classesWith P (Nat.card N * Nat.card Q)
  let C := Quotient (QuotientGroup.rightRel H)
  obtain ⟨word, hw, hsection⟩ := exists_relativeHall_wordSection H z q hz hq
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  choose E hE hcls using hrep
  choose S α l hα hl hA using hE
  let a (x : X) : J ⊕ I → E x := Sum.elim (α x ∘ z) (l x)
  have ha (x : X) (i : J ⊕ I) : (S x).rightHom (a x i) = Sum.elim (H.subtype ∘ z) q i := by
    rcases i with j | i
    · exact hα x (z j)
    · exact hl x i
  let s (x : X) :=
    GroupExtension.sectionOfGeneratorLifts (S x) (Sum.elim (H.subtype ∘ z) q) word hw (a x) (ha x)
  have hs (x : X) (h : H) (u : Q) : s x (h.val * u) = α x h * s x u :=
    hsection (α x) (l x) h u
  let code (x : X) : {f // A f} × (C → J ⊕ I → N) :=
    (⟨((S x).conjAct.comp (α x), fun i => (S x).conjAct (l x i)), hA x⟩,
      fun c i => (s x).kernelCoordinate (s x (hallRightCosetRep H c) * a x i))
  have hinj : Function.Injective code := by
    intro x y hxy
    have hact := congrArg (fun e : {f // A f} × (C → J ⊕ I → N) => e.1.val) hxy
    have hHall := congrArg Prod.fst hact
    have hOr (h : H) : (S x).conjAct (α x h) = (S y).conjAct (α y h) :=
      DFunLike.congr_fun hHall h
    have hSameAct (i : J ⊕ I) : (S x).conjAct (a x i) = (S y).conjAct (a y i) := by
      rcases i with j | i
      · exact hOr (z j)
      · exact congrFun (congrArg Prod.snd hact) i
    have hDefect (u : Q) (i : J ⊕ I) :
        (s x).kernelCoordinate (s x u * a x i) =
          (s y).kernelCoordinate (s y u * a y i) := by
      let c : C := Quotient.mk'' u
      let h := hallRightCosetLeft H u
      have hu : h.val * hallRightCosetRep H c = u := hallRightCosetLeft_mul_rep H u
      have hC : (s x).kernelCoordinate (s x (hallRightCosetRep H c) * a x i) =
          (s y).kernelCoordinate (s y (hallRightCosetRep H c) * a y i) :=
        congrFun (congrFun (congrArg Prod.snd hxy) c) i
      rw [← hu, (s x).kernelCoordinate_mul_lift_left_coset H (α x) (hα x) (hs x),
        (s y).kernelCoordinate_mul_lift_left_coset H (α y) (hα y) (hs y), hOr h, hC]
    have he := GroupExtension.mulEquiv_of_same_generator_data (S x) (S y)
      (Sum.elim (H.subtype ∘ z) q) word hw (a x) (a y) (ha x) (ha y) hSameAct hDefect
    exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y)))
  have hcardC : Nat.card C = H.index :=
    (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)).trans H.index_eq_card.symm
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ({f // A f} × (C → J ⊕ I → N)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_mul, hcardC, Nat.card_sum,
        mul_comm (Nat.card J + Nat.card I) H.index]

/-- A uniform set of allowed action pairs yields a bound for all extensions
when every extension has a choice of lifts with an allowed action pair. -/
theorem gWith_extension_relativeHall_le_of_action_cover
    (N Q J I : Type) [Group N] [Finite N] [Group Q] [Finite Q] [Finite J] [Finite I]
    (H : Subgroup Q) (z : J → H) (q : I → Q) (hz : Subgroup.closure (Set.range z) = ⊤)
    (hq : Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤)
    (A : ((H →* MulAut N) × (I → MulAut N)) → Prop)
    (hA : ∀ E : FiniteGrp.{0}, Nonempty (_root_.GroupExtension N E Q) →
      ∃ S : _root_.GroupExtension N E Q, ∃ (α : H →* E) (l : I → E),
        (∀ h, S.rightHom (α h) = h.val) ∧ (∀ i, S.rightHom (l i) = q i) ∧
          A (S.conjAct.comp α, fun i => S.conjAct (l i))) :
    gWith (fun E => Nonempty (_root_.GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card {f // A f} * Nat.card N ^ (H.index * (Nat.card J + Nat.card I)) := by
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    (gWith_extension_relativeHall_generator_actions_le N Q J I H z q hz hq A)
  apply Set.image_mono
  rintro E ⟨hE, h⟩
  exact ⟨hE, hA E h⟩

/-- Coprime subgroup lifts may be counted using a conjugacy cover of their
actions. The other generators and the right coset transitions are
counted after making the common change of kernel identification. -/
theorem gWith_extension_relativeHall_le_of_coprime_and_actions
    (N Q J I : Type) [Group N] [Finite N] [Group Q] [Finite Q] [Finite J] [Finite I]
    (H : Subgroup Q) (z : J → H) (q : I → Q) (hz : Subgroup.closure (Set.range z) = ⊤)
    (hq : Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤)
    (hcop : (Nat.card N).Coprime (Nat.card H))
    (B : (H →* MulAut N) → Prop)
    (hB : ∀ a : H →* MulAut N, ∃ e : MulAut N, B ((MulAut.conj e).toMonoidHom.comp a)) :
    gWith (fun E => Nonempty (_root_.GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card {a // B a} * Nat.card (MulAut N) ^ Nat.card I *
        Nat.card N ^ (H.index * (Nat.card J + Nat.card I)) := by
  let A : ((H →* MulAut N) × (I → MulAut N)) → Prop := fun f => B f.1
  have h := gWith_extension_relativeHall_le_of_action_cover N Q J I H z q hz hq A (by
    rintro E ⟨S⟩
    obtain ⟨α, hα⟩ := S.exists_subgroup_lift_of_coprime H hcop
    let l : I → E := Function.surjInv S.rightHom_surjective ∘ q
    obtain ⟨e, he⟩ := hB (S.conjAct.comp α)
    have hChange : (changeKernel e⁻¹ S).conjAct.comp α =
        (MulAut.conj e).toMonoidHom.comp (S.conjAct.comp α) := by
      apply MonoidHom.ext
      intro h
      change (changeKernel e⁻¹ S).conjAct (α h) = _
      rw [conjAct_changeKernel_eq, inv_inv]
      rfl
    exact ⟨changeKernel e⁻¹ S, α, l, hα, fun i => Function.surjInv_eq S.rightHom_surjective (q i),
      hChange.symm ▸ he⟩)
  have hcard : Nat.card {f // A f} = Nat.card {a // B a} * Nat.card (MulAut N) ^ Nat.card I := by
    let e : {f // A f} ≃ {a // B a} × (I → MulAut N) :=
      { toFun := fun f => (⟨f.val.1, f.property⟩, f.val.2)
        invFun := fun f => ⟨(f.1.val, f.2), f.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun]
  rwa [hcard] at h

/-- In the coprime case the subgroup lifts in every extension. The
transition exponent is the subgroup index times the number of generators. -/
theorem gWith_extension_relativeHall_le_of_coprime
    (N Q J I : Type) [Group N] [Finite N] [Group Q] [Finite Q] [Finite J] [Finite I]
    (H : Subgroup Q) (z : J → H) (q : I → Q) (hz : Subgroup.closure (Set.range z) = ⊤)
    (hq : Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤)
    (hcop : (Nat.card N).Coprime (Nat.card H)) :
    gWith (fun E => Nonempty (_root_.GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card (H →* MulAut N) * Nat.card (MulAut N) ^ Nat.card I *
        Nat.card N ^ (H.index * (Nat.card J + Nat.card I)) := by
  let B : (H →* MulAut N) → Prop := fun _ => True
  have h := gWith_extension_relativeHall_le_of_coprime_and_actions N Q J I H z q hz hq hcop B
    (fun _ => ⟨1, trivial⟩)
  have hcard : Nat.card {a // B a} = Nat.card (H →* MulAut N) := by
    exact Nat.card_congr
      { toFun := Subtype.val
        invFun := fun a => ⟨a, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rwa [hcard] at h

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_relativeHall_generator_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_relativeHall_generator_actions_le

/-- info: 'Erdos1160.gWith_extension_relativeHall_le_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_relativeHall_le_of_coprime

/-- info: 'Erdos1160.gWith_extension_relativeHall_le_of_coprime_and_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_relativeHall_le_of_coprime_and_actions
