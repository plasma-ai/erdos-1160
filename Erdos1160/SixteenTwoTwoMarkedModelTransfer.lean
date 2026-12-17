module

public import Erdos1160.ElementaryBinaryWordChart
public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.GroupExtension.Basic

import Mathlib.Tactic.Group

/-!
# Marked extensions of the cyclic-sixteen mixed Frattini type

An order-two extension with a primitive lift square is determined by that
square and the conjugation action of the lift. The comparison preserves the
image of the kernel, so it can be used in a second extension with that image
marked.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The abelian Frattini group of type cyclic sixteen times two cyclic twos. -/
abbrev SixteenTwoTwoKernel := Multiplicative (ZMod 16 × ZMod 2 × ZMod 2)

/-- The prescribed primitive square in the fixed Frattini group. -/
def sixteenTwoTwoSquare : SixteenTwoTwoKernel := Multiplicative.ofAdd (1, 0, 0)

/-- The binary quotient of a marked kernel extension. -/
abbrev SixteenTwoTwoBinaryOne := Multiplicative (Fin 1 → ZMod 2)

/-- One marked reference extension with its normalized lift. -/
structure SixteenTwoTwoMarkedReference (H : Type) [Group H] where
  extension : GroupExtension SixteenTwoTwoKernel H SixteenTwoTwoBinaryOne
  lift : H
  lift_quotient : extension.rightHom lift = Multiplicative.ofAdd (Pi.single (0 : Fin 1) 1)
  lift_square : lift ^ 2 = extension.inl sixteenTwoTwoSquare

/-- The local conjugacy certificate for primitive squares and involutive actions. -/
def SixteenTwoTwoPrimitiveActionCover (actions : Fin 3 → MulAut SixteenTwoTwoKernel) : Prop :=
  ∀ (a : SixteenTwoTwoKernel) (α : MulAut SixteenTwoTwoKernel),
    a ^ 8 ≠ 1 → α ^ 2 = 1 → α a = a →
    ∃ (i : Fin 3) (u : MulAut SixteenTwoTwoKernel),
      u sixteenTwoTwoSquare = a ∧ ∀ z, α (u z) = u (actions i z)

private theorem primitive_square_action_conditions {H : Type} [Group H]
    (S : GroupExtension SixteenTwoTwoKernel H SixteenTwoTwoBinaryOne)
    (x : H) (a : SixteenTwoTwoKernel) (ha : x ^ 2 = S.inl a) :
    S.conjAct x ^ 2 = 1 ∧ S.conjAct x a = a := by
  constructor
  · rw [← map_pow, ha]
    apply MulEquiv.ext
    intro z
    apply S.inl_injective
    rw [S.inl_conjAct_comm, MulAut.one_apply]
    have haz : S.inl a * S.inl z = S.inl z * S.inl a := by
      rw [← map_mul, mul_comm a z, map_mul]
    rw [haz, mul_inv_cancel_right]
  · apply S.inl_injective
    rw [S.inl_conjAct_comm, ← ha, pow_two]
    group

/-- The fixed one-lift data transport to a reference and preserve the kernel inclusion. -/
theorem exists_sixteenTwoTwo_marked_model {H : Type} [Group H]
    {M : Fin 3 → Type} [∀ i, Group (M i)]
    (ref : ∀ i, SixteenTwoTwoMarkedReference (M i))
    (cover : SixteenTwoTwoPrimitiveActionCover
      (fun i => (ref i).extension.conjAct (ref i).lift))
    (S : GroupExtension SixteenTwoTwoKernel H SixteenTwoTwoBinaryOne)
    (x : H) (a : SixteenTwoTwoKernel)
    (hx : S.rightHom x = Multiplicative.ofAdd (Pi.single (0 : Fin 1) 1))
    (ha : x ^ 2 = S.inl a) (ha8 : a ^ 8 ≠ 1) :
    ∃ (i : Fin 3) (u : MulAut SixteenTwoTwoKernel) (e : H ≃* M i),
      (∀ z, e (S.inl (u z)) = (ref i).extension.inl z) ∧
      S.inl.range.map e.toMonoidHom = (ref i).extension.inl.range := by
  obtain ⟨hα, hfix⟩ := primitive_square_action_conditions S x a ha
  obtain ⟨i, u, hu, haction⟩ := cover a (S.conjAct x) ha8 hα hfix
  let T := changeKernel u S
  have hT : T.conjAct x = (ref i).extension.conjAct (ref i).lift := by
    apply MulEquiv.ext
    intro z
    apply u.injective
    apply S.inl_injective
    change T.inl (T.conjAct x z) = S.inl (u ((ref i).extension.conjAct (ref i).lift z))
    rw [T.inl_conjAct_comm, ← haction z, S.inl_conjAct_comm]
    rfl
  have hTsq : x ^ 2 = T.inl sixteenTwoTwoSquare := by
    change x ^ 2 = S.inl (u sixteenTwoTwoSquare)
    rw [hu, ha]
  have hbasis (j : Fin 1) : T.rightHom x = Multiplicative.ofAdd (Pi.single j 1) := by
    rw [Subsingleton.elim j 0]
    exact hx
  have hrefbasis (j : Fin 1) :
      (ref i).extension.rightHom (ref i).lift = Multiplicative.ofAdd (Pi.single j 1) := by
    rw [Subsingleton.elim j 0]
    exact (ref i).lift_quotient
  obtain ⟨e, heword⟩ := exists_mulEquiv_of_same_elementary_lifts T (ref i).extension
    (fun _ : Fin 1 => x) (fun _ : Fin 1 => (ref i).lift) (fun _ => hT)
    (fun _ => ⟨sixteenTwoTwoSquare, hTsq, (ref i).lift_square⟩)
    (by
      intro j k hjk
      have hkj : k = j := Subsingleton.elim k j
      subst k
      exact (lt_irrefl j hjk).elim)
    (elementaryExtensionWord_bijective_of_binary_lifts T _ hbasis)
    (elementaryExtensionWord_bijective_of_binary_lifts (ref i).extension _ hrefbasis)
  have hmark (z : SixteenTwoTwoKernel) : e (S.inl (u z)) = (ref i).extension.inl z := by
    simpa [elementaryExtensionWord, T, changeKernel] using
      heword (z, ⟨[], List.Pairwise.nil⟩)
  refine ⟨i, u, e, hmark, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs, hsz⟩ := Subgroup.mem_map.mp hz
    obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp hs
    obtain ⟨c, rfl⟩ := u.surjective b
    exact MonoidHom.mem_range.mpr ⟨c, (hmark c).symm.trans hsz⟩
  · intro hz
    obtain ⟨c, rfl⟩ := MonoidHom.mem_range.mp hz
    exact Subgroup.mem_map.mpr ⟨S.inl (u c), ⟨u c, rfl⟩, hmark c⟩

/-- An isomorphism on a marked extension kernel also transports its marked image. -/
theorem map_mark_of_changeKernel {H M P Q : Type} [Group H] [Group M] [Group P] [Group Q]
    (T : GroupExtension H P Q) (K : Subgroup H) (e : H ≃* M) :
    (K.map e.toMonoidHom).map (changeKernel e.symm T).inl = K.map T.inl := by
  have he : (changeKernel e.symm T).inl.comp e.toMonoidHom = T.inl := by
    apply MonoidHom.ext
    intro z
    change T.inl (e.symm (e z)) = T.inl z
    rw [e.symm_apply_apply]
  rw [Subgroup.map_map, he]

end Erdos1160
