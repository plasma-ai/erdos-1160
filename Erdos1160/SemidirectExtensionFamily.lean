module

public import Erdos1160.SemidirectExtensionCount

/-!
# Counting the normal and complement actions
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct

/-- One kernel coordinate per complement element and complement generator
suffices to count extensions that admit the specified normal-factor lifts. -/
theorem gWith_semidirect_extension_generator_actions_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H]
    [Group T] [Finite T] [Finite I] (φ : T →* MulAut H)
    (z : I → T) (word : T → FreeGroup I) (hw : ∀ t, FreeGroup.lift z (word t) = t)
    (A : ((H →* MulAut N) × (I → MulAut N)) → Prop) :
    gWith (fun E => ∃ S : GroupExtension N E (H ⋊[φ] T), ∃ D : S.SemidirectSection, ∃ l : I → E,
      (∀ i, S.rightHom (l i) = inr (z i)) ∧
        (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
        A (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i)))
        (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
      Nat.card {f // A f} * Nat.card N ^ (Nat.card T * Nat.card I) := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* MulAut N) :=
    Finite.of_injective (fun f : H →* MulAut N => (f : H → MulAut N)) DFunLike.coe_injective
  let Q := H ⋊[φ] T
  let P (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E Q, ∃ D : S.SemidirectSection, ∃ l : I → E,
    (∀ i, S.rightHom (l i) = inr (z i)) ∧
      (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
      A (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i))
  let X := classesWith P (Nat.card N * Nat.card Q)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  choose E hP hcls using hrep
  choose S D l hl hv hA using hP
  let code (x : X) : {f // A f} × (T → I → N) :=
    (⟨((S x).conjAct.comp (D x).normalLift, fun i => (S x).conjAct (l x i)), hA x⟩,
      fun t i => (D x).toSection.kernelCoordinate ((D x).complementLift t * l x i))
  have hinj : Function.Injective code := by
    intro x y h
    have ha := congrArg (fun c : {f // A f} × (T → I → N) => c.1.val) h
    have hf := congrArg Prod.snd h
    have he := nonempty_mulEquiv_of_semidirect_extension_data (D x) (D y) z word hw
      (l x) (l y) (hl x) (hl y) (hv x) (hv y) (congrArg Prod.fst ha)
      (congrFun (congrArg Prod.snd ha)) (fun t i => congrFun (congrFun hf t) i)
    apply Subtype.ext
    exact (hcls x).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls y))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ({f // A f} × (T → I → N)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ← pow_mul, mul_comm (Nat.card I)]

end Erdos1160

/-- info: 'Erdos1160.gWith_semidirect_extension_generator_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_semidirect_extension_generator_actions_le
