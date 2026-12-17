module

public import Erdos1160.CommonFixedFrattiniChart
public import Erdos1160.RankSixElementaryCyclicAction
import all Erdos1160.CommonFixedFrattiniChart
import all Erdos1160.CoupledActiveExtension

/-!
# An obstruction to cyclic action on elementary Frattini subgroups

When all nontrivial conjugation actions fix the same subgroup, every square
lies in that subgroup. An elementary Frattini kernel must then be fixed
pointwise.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

private theorem inverse_eq_self_of_square_eq_one {G : Type*} [Group G] {x : G}
    (h : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using h)

/-- An elementary Frattini subgroup cannot have a proper fixed subgroup
shared by all its nontrivial conjugation actions. -/
theorem common_fixed_subgroup_eq_top_of_frattini_extension {N E Q : Type*}
    [CommGroup N] [Group E] [Finite E] [CommGroup Q]
    (S : GroupExtension N E Q) (W : Subgroup N)
    (hE : IsPGroup 2 E) (hΦ : S.inl.range = frattini E)
    (hN : ∀ z : N, z ^ 2 = 1) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hW : ∀ x : E, S.conjAct x = 1 ∨ ∀ z : N, z ∈ W ↔ S.conjAct x z = z)
    (hex : ∃ x : E, S.conjAct x ≠ 1) : W = ⊤ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hex
  have hfixed := (hW x₀).resolve_left hx₀
  have hsquare (x : E) : ∃ a : N, x ^ 2 = S.inl a := by
    have hk : x ^ 2 ∈ S.rightHom.ker := by
      change S.rightHom (x ^ 2) = 1
      rw [map_pow, hQ]
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
    exact ⟨a, ha.symm⟩
  have haW (x : E) (a : N) (ha : x ^ 2 = S.inl a) : a ∈ W := by
    rcases hW x with hpassive | hactive
    · obtain ⟨b, hb⟩ := chart_swap S x₀ x
      have h := activePairRelation_of_lifts S x₀ x (S.conjAct x₀) rfl hpassive a b ha hb
      change S.conjAct x₀ a * a⁻¹ * b ^ 2 = 1 at h
      rw [hN, mul_one, mul_inv_eq_one] at h
      exact (hfixed a).mpr h
    · exact (hactive a).mpr (fixed_square_of_active_lift S x a ha)
  let H := W.map S.inl
  have hcentral : H ≤ center E := by
    rintro _ ⟨z, hz, rfl⟩
    apply mem_center_iff.mpr
    intro x
    have hfix : S.conjAct x z = z := by
      rcases hW x with h | h
      · rw [h, MulAut.one_apply]
      · exact (h z).mp hz
    have h := S.inl_conjAct_comm (e := x) (n := z)
    rw [hfix] at h
    exact (eq_mul_inv_iff_mul_eq.mp h).symm
  let : H.Normal := normal_of_le_center hcentral
  let q := QuotientGroup.mk' H
  have hsq (x : E) : q x ^ 2 = 1 := by
    obtain ⟨a, ha⟩ := hsquare x
    rw [← map_pow, ha]
    exact (QuotientGroup.eq_one_iff (N := H) (S.inl a)).mpr ⟨a, haW x a ha, rfl⟩
  have hcomm (x y : E) : q x * q y = q y * q x := by
    have h := inverse_eq_self_of_square_eq_one (hsq (x * y))
    rw [map_mul, mul_inv_rev, inverse_eq_self_of_square_eq_one (hsq x),
      inverse_eq_self_of_square_eq_one (hsq y)] at h
    exact h.symm
  have hsub := exponentTwoLayer_top_le_ker q hcomm hsq
  rw [exponentTwoLayer_top_eq_frattini hE, ← hΦ] at hsub
  apply top_unique
  intro z _
  have hz := hsub (show S.inl z ∈ S.inl.range from ⟨z, rfl⟩)
  change q (S.inl z) = 1 at hz
  obtain ⟨u, hu, huz⟩ := (QuotientGroup.eq_one_iff (N := H) (S.inl z)).mp hz
  exact (S.inl_injective huz) ▸ hu

/-- The centralizer of an elementary Frattini subgroup cannot have index
two in a finite two-group. -/
theorem frattini_centralizer_index_ne_two_of_elementary {P : Type}
    [Group P] [Finite P] (hp : IsPGroup 2 P)
    (hΦ : ∀ z : frattini P, z ^ 2 = 1) :
    (centralizer (frattini P : Set P)).index ≠ 2 := by
  intro hindex
  let GΦ : Group (frattini P) := inferInstance
  let : CommGroup (frattini P) := { GΦ with
    mul_comm := by
      intro x y
      have h := inverse_eq_self_of_square_eq_one (hΦ (x * y))
      rw [mul_inv_rev, inverse_eq_self_of_square_eq_one (hΦ x),
        inverse_eq_self_of_square_eq_one (hΦ y)] at h
      exact h.symm }
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let Q := Multiplicative (Fin (Group.rank P) → ZMod 2)
  let S := extensionOfQuotient (frattini P) e
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hrange : S.inl.range = frattini P := S.range_inl_eq_ker_rightHom.trans hker
  have hQ (x : Q) : x ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    change ((2 : ℕ) • Multiplicative.toAdd x) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have hcard : Nat.card S.conjAct.range = 2 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr S.rightHom_surjective, Subgroup.map_top,
      card_extension_commKernel_action_range, hrange, hindex]
  obtain ⟨a, ha, hu⟩ := (Nat.card_eq_two_iff' (1 : S.conjAct.range)).mp hcard
  let α : MulAut (frattini P) := a.val
  have hα : α ≠ 1 := fun h => ha (Subtype.ext h)
  let W := α.toMonoidHom.eqLocus (MonoidHom.id _)
  have hW (x : P) : S.conjAct x = 1 ∨
      ∀ z : frattini P, z ∈ W ↔ S.conjAct x z = z := by
    by_cases hx : S.conjAct x = 1
    · exact Or.inl hx
    · have hne : S.conjAct.rangeRestrict x ≠ 1 := fun h => hx (congrArg Subtype.val h)
      have heq : S.conjAct x = α := congrArg Subtype.val (hu _ hne)
      exact Or.inr fun z => by
        rw [heq]
        exact Iff.rfl
  have hnontrivial : ∃ x : P, S.conjAct x ≠ 1 := by
    obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp a.property
    exact ⟨x, fun h => hα (hx.symm.trans h)⟩
  have ht := common_fixed_subgroup_eq_top_of_frattini_extension S W hp hrange hΦ hQ hW hnontrivial
  apply hα
  apply MulEquiv.ext
  intro z
  exact show z ∈ W from ht ▸ mem_top z

end Erdos1160

/-- info: 'Erdos1160.frattini_centralizer_index_ne_two_of_elementary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_centralizer_index_ne_two_of_elementary
