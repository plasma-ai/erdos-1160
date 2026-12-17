module

public import Erdos1160.SemidirectExtensionFamily
public import Erdos1160.SemidirectGeneratorLifts
public import Erdos1160.SemidirectActionBudget

/-!
# A compressed extension estimate from an action cover
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct

/-- An action cover with a bounded normal-factor action count and a specified
2-subgroup for each complement action gives a fixed-kernel extension bound. -/
theorem gWith_semidirect_extension_le_of_action_cover
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H]
    [Group T] [Finite T] [Finite I] (φ : T →* MulAut H)
    (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤) {n B : ℕ}
    (hcard : Nat.card N = 2 ^ n) (A : (H →* MulAut N) → Prop)
    (R : (H →* MulAut N) → Subgroup (MulAut N)) (hR : ∀ f, IsPGroup 2 (R f))
    (hA : Nat.card {f // A f} ≤ B)
    (hcover : ∀ (E : FiniteGrp.{0}) (_S : GroupExtension N E (H ⋊[φ] T)),
      ∃ (S' : GroupExtension N E (H ⋊[φ] T)) (α : H →* E) (l : I → E),
        (∀ h, S'.rightHom (α h) = inl h) ∧
        (∀ i, S'.rightHom (l i) = inr (z i)) ∧
        (∀ i h, l i * α h = α (φ (z i) h) * l i) ∧
        A (S'.conjAct.comp α) ∧ ∀ i, S'.conjAct (l i) ∈ R (S'.conjAct.comp α)) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
      (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
        B * 2 ^ (Nat.card I * (n ^ 2 / 2) + n * (Nat.card T * Nat.card I)) := by
  classical
  let Q := H ⋊[φ] T
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  let word (t : T) := if t = 1 then 1 else Function.surjInv hsurj t
  have h1 : word 1 = 1 := by simp [word]
  have hw (t : T) : FreeGroup.lift z (word t) = t := by
    by_cases h : t = 1 <;> simp [word, h, Function.surjInv_eq]
  let P (a : (H →* MulAut N) × (I → MulAut N)) : Prop := A a.1 ∧ ∀ i, a.2 i ∈ R a.1
  have hpred : (fun E : FiniteGrp.{0} => Nonempty (GroupExtension N E Q)) =
      (fun E : FiniteGrp.{0} => ∃ S : GroupExtension N E Q, ∃ D : S.SemidirectSection, ∃ l : I → E,
        (∀ i, S.rightHom (l i) = inr (z i)) ∧
          (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
          P (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i))) := by
    funext E
    apply propext
    constructor
    · rintro ⟨S⟩
      obtain ⟨S', α, l, hα, hl, hc, hA', hR'⟩ := hcover E S
      let D := S'.semidirectSectionOfGeneratorLifts α hα z word hw h1 l hl hc
      exact ⟨S', D, l, hl, fun _ => rfl, hA', hR'⟩
    · rintro ⟨S, _⟩
      exact ⟨S⟩
  have hcount := gWith_semidirect_extension_generator_actions_le N H T I φ z word hw P
  have hcode := (card_normal_and_complement_actions_le N H I hcard A R hR).trans
    (Nat.mul_le_mul_right _ hA)
  change gWith (fun E => Nonempty (GroupExtension N E Q)) _ ≤ _
  rw [hpred]
  calc
    _ ≤ Nat.card {f // P f} * Nat.card N ^ (Nat.card T * Nat.card I) := hcount
    _ ≤ (B * 2 ^ (Nat.card I * (n ^ 2 / 2))) * (2 ^ n) ^ (Nat.card T * Nat.card I) := by
      rw [← hcard]
      exact Nat.mul_le_mul_right _ hcode
    _ = _ := by rw [← pow_mul, mul_assoc, ← pow_add]

end Erdos1160

/-- info: 'Erdos1160.gWith_semidirect_extension_le_of_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_semidirect_extension_le_of_action_cover
