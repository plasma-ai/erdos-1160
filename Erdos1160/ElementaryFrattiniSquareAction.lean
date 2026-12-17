module

public import Erdos1160.FrattiniQuotientStructure
public import Erdos1160.RankSixElementaryCyclicAction
import Erdos1160.SingleActiveExtension
import Mathlib.Tactic.Group

/-!
# Square coordinates in an elementary Frattini extension

Every square is fixed by its own conjugation action. Its deviation under
any other action lies in the image of the first action's deviation.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

/-- A normal subgroup containing all squares of a finite 2-group contains
the Frattini subgroup. -/
theorem frattini_le_normal_of_squares_mem {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (K : Subgroup P) [K.Normal] (hs : ∀ y : P, y ^ 2 ∈ K) :
    frattini P ≤ K := by
  let q := QuotientGroup.mk' K
  have hq (y : P) : q y ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (hs y)
  have hi (y : P) : (q y)⁻¹ = q y :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hq y)
  have hc (x y : P) : Commute (q x) (q y) := by
    have h := hi (x * y)
    rw [map_mul, mul_inv_rev, hi x, hi y] at h
    exact h.symm
  have h := exponentTwoLayer_top_le_ker q hc hq
  rwa [exponentTwoLayer_top_eq_frattini hP, show q.ker = K from QuotientGroup.ker_mk' K] at h

private theorem square_lift_swap {N E Q : Type*} [Group N] [Group E] [CommGroup Q]
    (S : GroupExtension N E Q) (x y : E) :
    ∃ b : N, y * x = S.inl b * (x * y) := by
  have hk : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

/-- The deviation of a square coefficient under any lift belongs to the
image of the conjugation deviation of the lift being squared. -/
theorem elementary_extension_square_deviation {N E Q : Type*}
    [CommGroup N] [Group E] [CommGroup Q] (S : GroupExtension N E Q)
    (hN : ∀ b : N, b ^ 2 = 1) (x y : E) (s : N) (hs : x ^ 2 = S.inl s) :
    ∃ b : N, S.conjAct y s * s⁻¹ = S.conjAct x b * b⁻¹ := by
  obtain ⟨b, hb⟩ := square_lift_swap S x y
  have hyx : MulAut.conj y x = S.inl b * x := by
    change y * x * y⁻¹ = S.inl b * x
    rw [hb]
    group
  have hys : MulAut.conj y (x ^ 2) = S.inl (S.conjAct y s) := by
    rw [hs, S.inl_conjAct_comm]
    rfl
  have hm : S.inl (S.conjAct x b) * x = x * S.inl b := by
    rw [S.inl_conjAct_comm]
    group
  have hbs : (S.inl b * x) ^ 2 = S.inl (b * S.conjAct x b) * x ^ 2 := by
    calc
      _ = S.inl b * ((x * S.inl b) * x) := by rw [pow_two]; group
      _ = S.inl b * ((S.inl (S.conjAct x b) * x) * x) := by rw [hm]
      _ = _ := by rw [map_mul, pow_two]; group
  have h := map_pow (MulAut.conj y) x 2
  rw [hys, hyx, hbs, hs, ← map_mul] at h
  have he := S.inl_injective h
  have hi : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hN b)
  exact ⟨b, by rw [he, mul_inv_cancel_right, hi, mul_comm]⟩

/-- No elementary abelian Frattini kernel has conjugation image of order two. -/
theorem elementary_frattini_action_card_ne_two {N P Q : Type*}
    [CommGroup N] [Group P] [Finite P] [CommGroup Q] (hP : IsPGroup 2 P)
    (S : GroupExtension N P Q) (hΦ : S.inl.range = frattini P)
    (hN : ∀ b : N, b ^ 2 = 1) (hQ : ∀ q : Q, q ^ 2 = 1) :
    Nat.card S.quotientActionOfCommKernel.range ≠ 2 := by
  intro hc
  let φ := S.quotientActionOfCommKernel
  obtain ⟨a, hane, hunique⟩ := (Nat.card_eq_two_iff' (1 : φ.range)).mp hc
  let α : MulAut N := a.val
  have hαne : α ≠ 1 := fun h => hane (Subtype.ext h)
  obtain ⟨q, hq⟩ := a.property
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  have hα : S.conjAct x = α := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
    exact hq
  have hact (y : P) : S.conjAct y = 1 ∨ S.conjAct y = α := by
    let b := φ.rangeRestrict (S.rightHom y)
    by_cases hb : b = 1
    · left
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
      change b.val = 1
      exact congrArg (fun z : φ.range => z.val) hb
    · right
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
      change b.val = α
      exact congrArg (fun z : φ.range => z.val) (hunique b hb)
  let W := α.toMonoidHom.eqLocus (MonoidHom.id N)
  let K := W.map S.inl
  have hKcent : K ≤ center P := by
    rintro _ ⟨b, hb, rfl⟩
    change α b = b at hb
    apply mem_center_iff.mpr
    intro y
    have hy : S.conjAct y b = b := by
      rcases hact y with h | h
      · rw [h, MulAut.one_apply]
      · rw [h, hb]
    have h := S.inl_conjAct_comm (e := y) (n := b)
    rw [hy] at h
    exact (eq_mul_inv_iff_mul_eq.mp h).symm
  let : K.Normal := normal_of_le_center hKcent
  have hsquare (y : P) : y ^ 2 ∈ K := by
    have hy : y ^ 2 ∈ S.rightHom.ker := by
      change S.rightHom (y ^ 2) = 1
      rw [map_pow, hQ]
    obtain ⟨s, hs⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
    rw [← hs]
    apply mem_map_of_mem
    change α s = s
    rcases hact y with h | h
    · obtain ⟨b, hb⟩ := elementary_extension_square_deviation S hN y x s hs.symm
      rw [hα, h, MulAut.one_apply, mul_inv_cancel] at hb
      exact mul_inv_eq_one.mp hb
    · have hfix := fixed_square_of_active_lift S y s hs.symm
      rwa [h] at hfix
  have hincl := frattini_le_normal_of_squares_mem hP K hsquare
  rw [← hΦ] at hincl
  apply hαne
  apply MulEquiv.ext
  intro b
  obtain ⟨c, hc', hcb⟩ := hincl (show S.inl b ∈ S.inl.range from ⟨b, rfl⟩)
  have he := S.inl_injective hcb
  change α c = c at hc'
  exact he ▸ hc'

/-- An elementary abelian Frattini subgroup of a finite 2-group cannot have
centralizer of index two. -/
theorem elementary_frattini_centralizer_index_ne_two {N P : Type}
    [CommGroup N] [Group P] [Finite P] (hP : IsPGroup 2 P) (u : frattini P ≃* N)
    (hN : ∀ b : N, b ^ 2 = 1) :
    (centralizer (frattini P : Set P)).index ≠ 2 := by
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  have hQ (q : Multiplicative (Fin (Group.rank P) → ZMod 2)) : q ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    change ((2 : ℕ) • q.toAdd) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have h := elementary_frattini_action_card_ne_two hP S hΦ hN hQ
  rwa [card_extension_commKernel_action_range, hΦ] at h

end Erdos1160

/-- info: 'Erdos1160.elementary_frattini_centralizer_index_ne_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementary_frattini_centralizer_index_ne_two
