module

public import Erdos1160.GroupExtensionKernelCount

/-!
# Counting extensions over quotients of a given order

A uniform bound for each allowed quotient isomorphism class gives a bound
for all extensions with quotients of that order.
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

/-- Sum a uniform bound over the allowed isomorphism classes of quotients of order `q`. -/
theorem gWith_extensionOfKernelOrder_by_quotient_le (A : FiniteGrp.{0} → Prop) (k q B : ℕ)
    (transport : ∀ Q Q' : FiniteGrp.{0}, (Q ≃* Q') → A Q → A Q')
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = q → A Q →
      gWith (ExtensionOfKernelOrder k Q) (k * q) ≤ B) :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ A Q ∧
      ExtensionOfKernelOrder k Q E) (k * q) ≤ g q * B := by
  apply gWith_by_kernel_le (fun Q E => A Q ∧ ExtensionOfKernelOrder k Q E) q (k * q) B
  · rintro Q Q' E e ⟨hQ, N, hN, ⟨S⟩⟩
    exact ⟨transport Q Q' e.symm hQ, N, hN, ⟨changeQuotient e.symm S⟩⟩
  · intro Q hQ
    by_cases hA : A Q
    · simpa only [hA, true_and] using hB Q hQ hA
    · simp [gWith, hA]

end Erdos1160

/--
info: 'Erdos1160.gWith_extensionOfKernelOrder_by_quotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_by_quotient_le
