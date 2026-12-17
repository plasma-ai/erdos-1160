module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.SemidirectRelatorChart

/-!
# Counting semidirect extensions from complement relators

A generating family controls the automorphism data. A triangular tuple in
the complement controls the number of power and commutator defects.
-/

@[expose] public section

open SemidirectProduct

namespace Erdos1160

open PrimePresentation

/-- A class restriction and a finite set of allowed lift actions bound extensions
by one kernel coordinate per triangular relator. -/
theorem gWith_semidirect_extension_le_of_restricted_action_relator_cover
    {N H B I : Type} [Group N] [Finite N] [Group H] [Finite H] [Group B] [Finite B] [Finite I]
    (φ : B →* MulAut H) (z : I → B) (hz : Subgroup.closure (Set.range z) = ⊤)
    {u C : ℕ} (hB : Nat.card B = 2 ^ u)
    (R : FiniteGrp.{0} → Prop) (A : (H →* MulAut N) × (I → MulAut N) → Prop)
    (hActions : Nat.card {a // A a} ≤ C)
    (hcover : ∀ (E : FiniteGrp.{0}) (_S : GroupExtension N E (H ⋊[φ] B)), R E →
      ∃ (S' : GroupExtension N E (H ⋊[φ] B)) (α : H →* E) (l : I → E),
        (∀ h, S'.rightHom (α h) = inl h) ∧
        (∀ i, S'.rightHom (l i) = inr (z i)) ∧
        (∀ i h, l i * α h = α (φ (z i) h) * l i) ∧
        A (S'.conjAct.comp α, fun i => S'.conjAct (l i))) :
    gWith (fun E => R E ∧ Nonempty (GroupExtension N E (H ⋊[φ] B)))
      (Nat.card N * Nat.card (H ⋊[φ] B)) ≤ C * Nat.card N ^ (u + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite (H →* MulAut N) :=
    Finite.of_injective (fun a : H →* MulAut N => (a : H → MulAut N)) DFunLike.coe_injective
  obtain ⟨t⟩ := exists_triangularTuple hB
  obtain ⟨c⟩ := exists_primeRelatorWords (by decide : 0 < 2) t
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  let w (b : B) := if b = 1 then 1 else Function.surjInv hsurj b
  have hw (b : B) : FreeGroup.lift z (w b) = b := by
    by_cases h : b = 1 <;> simp [w, h, Function.surjInv_eq]
  have hw1 : w 1 = 1 := by simp [w]
  let Q := H ⋊[φ] B
  let X := classesWith (fun E => R E ∧ Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q)
  let Actions := {a // A a}
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E Q)
      (α : H →* E) (l : I → E),
      (∀ h, S.rightHom (α h) = inl h) ∧ (∀ i, S.rightHom (l i) = inr (z i)) ∧
      (∀ i h, l i * α h = α (φ (z i) h) * l i) ∧
      A (S.conjAct.comp α, fun i => S.conjAct (l i)) ∧
      cls E = x.val := by
    obtain ⟨E, ⟨_, hR, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨S', α, l, hα, hl, hc, hA⟩ := hcover E S hR
    exact ⟨E, S', α, l, hα, hl, hc, hA, hE⟩
  choose E S α l h using hrep
  let D (x : X) := (S x).semidirectSectionOfGeneratorLifts (α x) (h x).1 z w hw hw1
    (l x) (h x).2.1 (h x).2.2.1
  let encode (x : X) : Actions × ExtensionRelatorCode N u :=
    (⟨((S x).conjAct.comp (α x), fun i => (S x).conjAct (l x i)), (h x).2.2.2.1⟩,
      (D x).complementRelatorCode c)
  have hinj : Function.Injective encode := by
    intro x y hxy
    have hA : (S x).conjAct.comp (D x).normalLift = (S y).conjAct.comp (D y).normalLift :=
      congrArg (fun a : Actions × ExtensionRelatorCode N u => a.1.val.1) hxy
    have hL (i : I) : (S x).conjAct (l x i) = (S y).conjAct (l y i) :=
      congrArg (fun a : Actions × ExtensionRelatorCode N u => a.1.val.2 i) hxy
    have hword : (S x).conjAct.comp (FreeGroup.lift (l x)) =
        (S y).conjAct.comp (FreeGroup.lift (l y)) := by
      apply FreeGroup.lift.symm.injective
      funext i
      simpa only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
        FreeGroup.lift_apply_of]
        using hL i
    have he := (D x).nonempty_mulEquiv_of_complementRelatorCode hB c (D y) hA
      (fun j => DFunLike.congr_fun hword (w (t.generator j))) (congrArg Prod.snd hxy)
    exact Subtype.ext ((h x).2.2.2.2.symm.trans (((cls_eq_iff _ _).2 he).trans (h y).2.2.2.2))
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Actions × ExtensionRelatorCode N u) := Nat.card_le_card_of_injective encode hinj
    _ ≤ C * Nat.card N ^ (u + 1).choose 2 := by
      rw [Nat.card_prod, card_extensionRelatorCode]
      exact Nat.mul_le_mul_right _ hActions

/-- A cover of the actions of the normal factor and a generating family of the
complement gives a fixed-kernel bound with one digit per triangular relator. -/
theorem gWith_semidirect_extension_le_of_relator_cover
    {N H B I : Type} [Group N] [Finite N] [Group H] [Finite H] [Group B] [Finite B] [Finite I]
    (φ : B →* MulAut H) (z : I → B) (hz : Subgroup.closure (Set.range z) = ⊤)
    {u C : ℕ} (hB : Nat.card B = 2 ^ u)
    (A : (H →* MulAut N) → Prop) (R : (H →* MulAut N) → Subgroup (MulAut N))
    (hActions : Nat.card {a : (H →* MulAut N) × (I → MulAut N) //
      A a.1 ∧ ∀ i, a.2 i ∈ R a.1} ≤ C)
    (hcover : ∀ (E : FiniteGrp.{0}) (_S : GroupExtension N E (H ⋊[φ] B)),
      ∃ (S' : GroupExtension N E (H ⋊[φ] B)) (α : H →* E) (l : I → E),
        (∀ h, S'.rightHom (α h) = inl h) ∧
        (∀ i, S'.rightHom (l i) = inr (z i)) ∧
        (∀ i h, l i * α h = α (φ (z i) h) * l i) ∧
        A (S'.conjAct.comp α) ∧ ∀ i, S'.conjAct (l i) ∈ R (S'.conjAct.comp α)) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] B)))
      (Nat.card N * Nat.card (H ⋊[φ] B)) ≤ C * Nat.card N ^ (u + 1).choose 2 := by
  have h := gWith_semidirect_extension_le_of_restricted_action_relator_cover φ z hz hB
    (fun _ => True) (fun a => A a.1 ∧ ∀ i, a.2 i ∈ R a.1) hActions
    (fun E S _ => hcover E S)
  simpa only [true_and] using h

end Erdos1160

/-- info: 'Erdos1160.gWith_semidirect_extension_le_of_relator_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_semidirect_extension_le_of_relator_cover

/-- info: 'Erdos1160.gWith_semidirect_extension_le_of_restricted_action_relator_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_semidirect_extension_le_of_restricted_action_relator_cover
