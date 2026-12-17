module

public import Erdos1160.BinaryActionNormalize
public import Erdos1160.ElementaryBinaryWordChart
public import Erdos1160.OrderEightOuterAction
import Erdos1160.RankSevenFrattiniAction

/-!
# Normalized lifts over a nonabelian kernel of order eight

The action on the kernel's Frattini quotient descends to the quotient
of the extension. A lift with trivial outer action can be made to
centralize the kernel by multiplying it by a kernel element.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

private theorem extension_conjAct_inl {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (a : N) : S.conjAct (S.inl a) = MulAut.conj a := by
  ext b
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- The action on the order-four Frattini quotient factors through the extension quotient. -/
theorem exists_order_eight_extension_frattini_action {N E Q : Type*}
    [Group N] [Finite N] [Group E] [Group Q]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) (S : GroupExtension N E Q) :
    ∃ φ : Q →* MulAut (N ⧸ frattini N), ∀ x,
      φ (S.rightHom x) = frattiniQuotientMulAut N (S.conjAct x) := by
  let f := (frattiniQuotientMulAut N).comp S.conjAct
  have hker : S.rightHom.ker ≤ f.ker := by
    intro x hx
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hx
    change frattiniQuotientMulAut N (S.conjAct (S.inl a)) = 1
    rw [extension_conjAct_inl]
    apply MonoidHom.mem_ker.mp
    rw [ker_frattiniQuotientMulAut_eq_conj_range_of_nonabelian_order_eight hN hnc]
    exact ⟨a, rfl⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective S.rightHom S.rightHom_surjective
  let F := QuotientGroup.lift S.rightHom.ker f hker
  refine ⟨F.comp e.symm.toMonoidHom, fun x => ?_⟩
  change F (e.symm (e (QuotientGroup.mk' S.rightHom.ker x))) = f x
  rw [e.symm_apply_apply]
  rfl

private theorem exists_order_eight_lift_with_action {N E Q : Type*}
    [Group N] [Finite N] [Group E] [Group Q]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) (S : GroupExtension N E Q)
    (x : E) (α : MulAut N)
    (hα : frattiniQuotientMulAut N α = frattiniQuotientMulAut N (S.conjAct x)) :
    ∃ y : E, S.rightHom y = S.rightHom x ∧ S.conjAct y = α := by
  let f := frattiniQuotientMulAut N
  have hker : α * (S.conjAct x)⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hα, mul_inv_cancel]
  rw [ker_frattiniQuotientMulAut_eq_conj_range_of_nonabelian_order_eight hN hnc] at hker
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hker
  have hinl : S.rightHom (S.inl a) = 1 :=
    MonoidHom.mem_ker.mp (S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩)
  refine ⟨S.inl a * x, by rw [map_mul, hinl, one_mul], ?_⟩
  rw [map_mul, extension_conjAct_inl, ha, inv_mul_cancel_right]

/-- With binary quotient coordinates, lifts can be chosen to centralize the kernel
except for one lift. The all-trivial action is represented by choosing the identity. -/
theorem exists_order_eight_normalized_binary_lifts {N E : Type*}
    [Group N] [Finite N] [Group E] (d : ℕ) (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N)
    (S : GroupExtension N E (Multiplicative (Fin (d + 1) → ZMod 2))) :
    ∃ (T : GroupExtension N E (Multiplicative (Fin (d + 1) → ZMod 2))) (x : Fin (d + 1) → E)
      (α : MulAut N),
      Function.Bijective (elementaryExtensionWord T x) ∧
      (∀ i, T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      ∀ i, T.conjAct (x i) = if i = 0 then α else 1 := by
  classical
  let V := Multiplicative (Fin (d + 1) → ZMod 2)
  let v (i : Fin (d + 1)) : V := Multiplicative.ofAdd (Pi.single i 1)
  let f := frattiniQuotientMulAut N
  obtain ⟨φ, hφ⟩ := exists_order_eight_extension_frattini_action hN hnc S
  have hp : IsPGroup 2 V := IsPGroup.of_card (n := d + 1) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod])
  have hrange := card_two_group_action_on_order_eight_frattini_quotient_le hN hnc hp φ
  have hchoose :
      ∃ (e : V ≃* V), ∀ i : Fin (d + 1), i ≠ 0 → φ (e (v i)) = 1 := by
    by_cases ht : φ = 1
    · exact ⟨MulEquiv.refl V, fun _ _ => by rw [ht]; rfl⟩
    · have h : 1 < Nat.card φ.range := by
        by_contra! h
        exact ht (MonoidHom.range_eq_bot_iff.mp (Subgroup.eq_bot_of_card_le φ.range h))
      obtain ⟨e, a, ha, ha₂, hfirst, hrest⟩ :=
        exists_single_active_binary_action d φ (by omega)
      exact ⟨e, hrest⟩
  obtain ⟨e, he⟩ := hchoose
  choose y hy using fun i => S.rightHom_surjective (e (v i))
  let α := S.conjAct (y 0)
  have hmark (i : Fin (d + 1)) : f (if i = 0 then α else 1) = f (S.conjAct (y i)) := by
    by_cases hi : i = 0
    · subst i
      simp [α]
    · rw [ite_eq_right hi, map_one, ← hφ, hy]
      exact (he i hi).symm
  choose x hx hact using fun i => exists_order_eight_lift_with_action hN hnc S (y i) _ (hmark i)
  let T := remarkExtensionQuotient S e.symm
  have hT (i : Fin (d + 1)) : T.rightHom (x i) = v i := by
    change e.symm (S.rightHom (x i)) = v i
    rw [hx, hy, e.symm_apply_apply]
  exact ⟨T, x, α, elementaryExtensionWord_bijective_of_binary_lifts T x hT, hT,
    fun i => by rw [remarkExtensionQuotient_conjAct]; exact hact i⟩

end Erdos1160

/-- info: 'Erdos1160.exists_order_eight_normalized_binary_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order_eight_normalized_binary_lifts
