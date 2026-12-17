module

public import Erdos1160.RankFiveFourTwoTwoAutomorphisms
public import Erdos1160.RankFiveMixedSixteenParityObstruction

/-!
# Splitting the mixed rank-five Frattini action

The parity obstruction removes the shift on the elementary summand
whenever its linear action is trivial.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- Rank-five groups with mixed noncentral Frattini subgroup of type (C_4	imes C_2^2). -/
def RankFiveFourTwoTwoNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty (frattini P ≃* InversionMixedKernelSixteen) ∧ ¬ frattini P ≤ center P

/-- The Frattini extension has either a top-row action or a nontrivial
linear action on the elementary summand. -/
theorem rankFiveFourTwoTwo_extension_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (h : RankFiveFourTwoTwoNoncentralFrattini P) :
    ∃ S : GroupExtension InversionMixedKernelSixteen P RankFiveInversionBinaryQuotient,
      S.inl.range = frattini P ∧ (∃ x : P, S.conjAct x ≠ 1) ∧
      ((∀ x : P, ∃ (d : ZMod 2) (b : MixedSixteenPlane),
        S.conjAct x = mixedSixteenFullAut d b 0 mixedSixteenPlaneIdentity) ∨
        ∃ (x : P) (d : ZMod 2) (b c : MixedSixteenPlane) (T : MixedSixteenTwoPlaneBasis),
          S.conjAct x = mixedSixteenFullAut d b c T ∧ T ≠ mixedSixteenPlaneIdentity) := by
  classical
  obtain ⟨hrank, ⟨u⟩, hnoncentral⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveInversionBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hrank]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  have hne : ∃ x : P, S.conjAct x ≠ 1 := by
    by_contra! htrivial
    apply hnoncentral
    intro n hn
    rw [← hΦ] at hn
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hn
    apply mem_center_iff.mpr
    intro x
    have he := S.inl_conjAct_comm (e := x) (n := a)
    rw [htrivial x, MulAut.one_apply] at he
    exact (eq_mul_inv_iff_mul_eq.mp he).symm
  choose d b c T hact using fun x : P => mixed_sixteen_automorphism_coordinates (S.conjAct x)
  refine ⟨S, hΦ, hne, ?_⟩
  by_cases he : ∃ x : P, T x ≠ mixedSixteenPlaneIdentity
  · obtain ⟨x, hx⟩ := he
    exact Or.inr ⟨x, d x, b x, c x, T x, hact x, hx⟩
  · have hT (x : P) : T x = mixedSixteenPlaneIdentity := not_ne_iff.mp (fun hx => he ⟨x, hx⟩)
    have hshift := mixed_sixteen_frattini_parity_shift_eq_zero hp S hΦ c (by
      intro x a
      rw [hact, mixedSixteenFullAut_second, hT, mixedSixteenLinearMap_identity])
    exact Or.inl fun x => ⟨d x, b x, by rw [hact, hT, hshift]⟩

end Erdos1160

/-- info: 'Erdos1160.rankFiveFourTwoTwo_extension_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankFiveFourTwoTwo_extension_cover
