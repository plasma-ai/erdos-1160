module

public import Erdos1160.GroupExtensionKernelCount

/-!
# Summing over a restricted family of quotient isomorphism classes
-/

@[expose] public section

namespace Erdos1160

private def changeQuotient {N E Q Q' : Type} [Group N] [Group E] [Group Q] [Group Q']
    (e : Q ≃* Q') (S : GroupExtension N E Q) : GroupExtension N E Q' where
  inl := S.inl
  rightHom := e.toMonoidHom.comp S.rightHom
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by
    rw [S.range_inl_eq_ker_rightHom]
    ext x
    change (S.rightHom x = 1) ↔ e (S.rightHom x) = 1
    rw [← e.map_one, e.injective.eq_iff]
  rightHom_surjective := e.surjective.comp S.rightHom_surjective

/-- Replacing the quotient by an isomorphic group preserves the extension count. -/
theorem gWith_extensionOfKernelOrder_mulEquiv {Q Q' : Type} [Group Q] [Group Q']
    (e : Q ≃* Q') (k n : ℕ) :
    gWith (ExtensionOfKernelOrder k Q) n = gWith (ExtensionOfKernelOrder k Q') n := by
  have hP : ExtensionOfKernelOrder k Q = ExtensionOfKernelOrder k Q' := by
    funext E
    apply propext
    constructor
    · rintro ⟨N, hN, ⟨S⟩⟩
      exact ⟨N, hN, ⟨changeQuotient e S⟩⟩
    · rintro ⟨N, hN, ⟨S⟩⟩
      exact ⟨N, hN, ⟨changeQuotient e.symm S⟩⟩
  rw [hP]

/-- A uniform fixed-quotient bound need be multiplied only by the number
of relevant quotient classes. -/
theorem gWith_extensionOfKernelOrder_by_restricted_quotient_le (A : FiniteGrp.{0} → Prop)
    (k q B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = q → A Q →
      gWith (ExtensionOfKernelOrder k Q) (k * q) ≤ B) :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ A Q ∧
      ExtensionOfKernelOrder k Q E) (k * q) ≤ gWith A q * B := by
  classical
  let QClass := classesWith A q
  let X := classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ A Q ∧
    ExtensionOfKernelOrder k Q E) (k * q)
  have hrep (x : QClass) : ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ A Q ∧ cls Q = x.val := by
    obtain ⟨Q, ⟨hQ, hA⟩, hcls⟩ := x.property
    exact ⟨Q, hQ, hA, hcls⟩
  choose Q hQ hA hcls using hrep
  let Y (x : QClass) := classesWith (ExtensionOfKernelOrder k (Q x)) (k * q)
  have hcover (y : X) : ∃ x : QClass, y.val ∈ Y x := by
    obtain ⟨E, ⟨hE, Q₀, hQ₀, hA₀, N, hN, ⟨S⟩⟩, hclsE⟩ := y.property
    let x : QClass := ⟨cls Q₀, Q₀, ⟨hQ₀, hA₀⟩, rfl⟩
    obtain ⟨e⟩ := (cls_eq_iff _ _).1 (hcls x).symm
    exact ⟨x, E, ⟨hE, N, hN, ⟨changeQuotient e S⟩⟩, hclsE⟩
  let code (y : X) : Σ x : QClass, Y x := ⟨(hcover y).choose, y.val, (hcover y).choose_spec⟩
  have hinj : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun a : Σ x : QClass, Y x => a.2.val) h)
  let : Finite QClass := classesWith_finite A q
  let : Fintype QClass := Fintype.ofFinite QClass
  let : ∀ x : QClass, Finite (Y x) := fun _ => classesWith_finite _ _
  calc
    Nat.card X ≤ Nat.card (Σ x : QClass, Y x) := Nat.card_le_card_of_injective code hinj
    _ = ∑ x : QClass, Nat.card (Y x) := Nat.card_sigma
    _ ≤ ∑ _x : QClass, B := Finset.sum_le_sum fun x _ => hB (Q x) (hQ x) (hA x)
    _ = gWith A q * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_by_restricted_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_by_restricted_quotient_le
