module

public import Erdos1160.ElementaryEightActionSize
public import Erdos1160.RankSixElementaryCyclicAction

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

/-- A noncentral elementary Frattini subgroup of order eight has centralizer
of index two or four. -/
theorem rank_six_elementary_frattini_indices (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (hr : Group.rank P = 6) (hE : Nonempty ((frattini P) ≃* ElementaryKernelEight))
    (hn : ¬ frattini P ≤ center P) :
    (centralizer (frattini P : Set P)).index = 2 ∨
      (centralizer (frattini P : Set P)).index = 4 := by
  obtain ⟨u⟩ := hE
  have h₂ : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates h₂
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hφ : φ ≠ 1 := by
    intro he
    apply hn
    intro x hx
    have hx' : x ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, hker]
      exact hx
    obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp hx'
    apply mem_center_iff.mpr
    intro y
    have hα : S.conjAct y = 1 := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
      change φ (S.rightHom y) = 1
      rw [he, MonoidHom.one_apply]
    have hz := S.inl_conjAct_comm (e := y) (n := z)
    rw [hα, MulAut.one_apply] at hz
    exact (eq_mul_inv_iff_mul_eq.mp hz).symm
  have h := elementary_eight_binary_action_range_card φ hφ
  change Nat.card S.quotientActionOfCommKernel.range = 2 ∨
    Nat.card S.quotientActionOfCommKernel.range = 4 at h
  rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.rank_six_elementary_frattini_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_six_elementary_frattini_indices
