module

public import Erdos1160.GroupExtensionKernelCount

/-!
# Extensions with trivial kernel

A group with an exact sequence from a kernel of order one to a fixed
quotient is isomorphic to that quotient.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- An extension with trivial kernel is isomorphic to its quotient. -/
theorem nonempty_mulEquiv_of_extensionOfKernelOrder_one
    {Q : Type} [Group Q] {E : FiniteGrp.{0}}
    (h : ExtensionOfKernelOrder 1 Q E) : Nonempty (E ≃* Q) := by
  obtain ⟨N, hN, ⟨S⟩⟩ := h
  let : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp hN.le
  have hker : S.rightHom.ker = ⊥ := by
    rw [← S.range_inl_eq_ker_rightHom, MonoidHom.range_eq_bot_iff]
    ext x
    rw [show x = 1 from Subsingleton.elim _ _, map_one, MonoidHom.one_apply]
  exact ⟨MulEquiv.ofBijective S.rightHom
    ⟨(MonoidHom.ker_eq_bot_iff _).mp hker, S.rightHom_surjective⟩⟩

/-- Extensions of a fixed quotient with trivial kernel contribute at most one class. -/
theorem gWith_extensionOfKernelOrder_one_le (Q : Type) [Group Q] [Finite Q] (n : ℕ) :
    gWith (ExtensionOfKernelOrder 1 Q) n ≤ 1 := by
  let A := FiniteGrp.of Q
  have hsub : classesWith (ExtensionOfKernelOrder 1 Q) n ⊆ {cls A} := by
    rintro _ ⟨E, ⟨_, hE⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff E A).mpr
      (nonempty_mulEquiv_of_extensionOfKernelOrder_one hE))
  calc
    _ ≤ ({cls A} : Set _).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_extensionOfKernelOrder_one_le

end Erdos1160
