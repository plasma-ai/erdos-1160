module

public import Erdos1160.GroupExtensionCount
import Mathlib.Data.Fintype.Perm

/-!
# Counting extensions over kernels of a given order

The isomorphism class of the kernel determines which fixed-kernel estimate to use.
In the odd-part-three case, a normal subgroup with quotient isomorphic to the
permutation group on three points gives one such extension.
-/

@[expose] public section

namespace Erdos1160

/-- The group is an extension of `Q` by a group of order `k`. -/
def ExtensionOfKernelOrder (k : ℕ) (Q : Type) [Group Q] (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ Nonempty (GroupExtension N E Q)

/-- A normal subgroup and quotient isomorphism give a short exact sequence. -/
def extensionOfQuotient {E Q : Type} [Group E] [Group Q] (N : Subgroup E) [N.Normal]
    (e : E ⧸ N ≃* Q) : GroupExtension N E Q where
  inl := N.subtype
  rightHom := e.toMonoidHom.comp (QuotientGroup.mk' N)
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := by
    rw [Subgroup.range_subtype]
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← e.map_one, e.injective.eq_iff, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  rightHom_surjective := e.surjective.comp (QuotientGroup.mk'_surjective N)

/-- A literal normal subgroup and quotient isomorphism exhibit an extension. -/
theorem extensionOfKernelOrder_of_quotient {E : FiniteGrp.{0}} {Q : Type} [Group Q]
    (N : Subgroup E) [N.Normal] (e : E ⧸ N ≃* Q) :
    ExtensionOfKernelOrder (Nat.card N) Q E :=
  ⟨FiniteGrp.of N, rfl, ⟨extensionOfQuotient N e⟩⟩

/-- Transport an extension along a kernel isomorphism. -/
def changeKernel {N N' E Q : Type} [Group N] [Group N'] [Group E] [Group Q]
    (e : N' ≃* N) (S : GroupExtension N E Q) : GroupExtension N' E Q where
  inl := S.inl.comp e.toMonoidHom
  rightHom := S.rightHom
  inl_injective := S.inl_injective.comp e.injective
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective,
      Subgroup.map_top, S.range_inl_eq_ker_rightHom]
  rightHom_surjective := S.rightHom_surjective

/-- Sum a uniform bound over the isomorphism classes of kernels of order `k`. -/
theorem gWith_by_kernel_le (P : FiniteGrp.{0} → FiniteGrp.{0} → Prop) (k n C : ℕ)
    (transport : ∀ N N' E : FiniteGrp.{0}, (N' ≃* N) → P N E → P N' E)
    (hC : ∀ N : FiniteGrp.{0}, Nat.card N = k → gWith (P N) n ≤ C) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ P N E) n ≤ g k * C := by
  classical
  let K := (cls '' {N : FiniteGrp.{0} | Nat.card N = k})
  have hrep (x : K) : ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ cls N = x.val := by
    obtain ⟨N, hN, h⟩ := x.property
    exact ⟨N, hN, h⟩
  let N (x : K) := (hrep x).choose
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧ P N E) n
  let Y (x : K) := classesWith (P (N x)) n
  have hcover (y : X) : ∃ x : K, y.val ∈ Y x := by
    obtain ⟨E, ⟨hE, K₀, hK₀, hP⟩, hcls⟩ := y.property
    let x : K := ⟨cls K₀, ⟨K₀, hK₀, rfl⟩⟩
    have he : cls (N x) = cls K₀ := (hrep x).choose_spec.2
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp he
    exact ⟨x, E, ⟨hE, transport K₀ (N x) E e hP⟩, hcls⟩
  let encode (y : X) : Σ x : K, Y x := ⟨(hcover y).choose, y.val, (hcover y).choose_spec⟩
  have hencode : Function.Injective encode := by
    intro y z h
    apply Subtype.ext
    exact congrArg (fun w : Σ x : K, Y x => w.2.val) h
  let : Finite K := classes_finite k
  let : Fintype K := Fintype.ofFinite _
  let : ∀ x : K, Finite (Y x) := fun _ => classesWith_finite _ _
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ x : K, Y x) := Nat.card_le_card_of_injective encode hencode
    _ = ∑ x : K, Nat.card (Y x) := Nat.card_sigma
    _ ≤ ∑ _ : K, C := Finset.sum_le_sum fun x _ => hC (N x) (hrep x).choose_spec.1
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl

/-- A uniform automorphism bound gives a uniform extension count per kernel class. -/
theorem gWith_extensionOfKernelOrder_le (Q : Type) [Group Q] [Finite Q] (k A : ℕ)
    (hA : ∀ K : FiniteGrp.{0}, Nat.card K = k → Nat.card (MulAut K) ≤ A) :
    gWith (ExtensionOfKernelOrder k Q) (k * Nat.card Q) ≤
      g k * (A ^ (Nat.card Q - 1) * k ^ (Nat.card Q - 1) ^ 2) := by
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    have hb := gWith_extension_le N Q
    rw [hN] at hb
    exact hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hA N hN) _))

/-- The extension count for the nonnormal Sylow two case in odd part three. -/
theorem gWith_symmetricThree_extension_le (k A : ℕ)
    (hA : ∀ N : FiniteGrp.{0}, Nat.card N = k → Nat.card (MulAut N) ≤ A) :
    gWith (ExtensionOfKernelOrder k (Equiv.Perm (Fin 3))) (k * 6) ≤
      g k * (A ^ 5 * k ^ 25) := by
  have hQ : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  simpa only [hQ, Nat.reduceSub, Nat.reducePow] using
    gWith_extensionOfKernelOrder_le (Equiv.Perm (Fin 3)) k A hA

end Erdos1160

/-- info: 'Erdos1160.gWith_symmetricThree_extension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_symmetricThree_extension_le
