module

public import Erdos1160.GeneratorExtensionCount

import all Erdos1160.GeneratorExtensionCount
import Mathlib.Tactic.Group

/-!
# Comparing extensions with normalized sections

The transition data of arbitrary normalized sections determine the
extension when the actions of the generator lifts also agree.
-/

@[expose] public section

namespace Erdos1160.GroupExtension

variable {N E E' Q ι : Type*} [Group N] [Group E] [Group E'] [Group Q]

/-- Equal actions and transitions for a generating family give isomorphic
extensions, using any sections that send the identity to the identity. -/
theorem mulEquiv_of_same_normalized_generator_data (S : _root_.GroupExtension N E Q)
    (T : _root_.GroupExtension N E' Q) (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (s : S.Section) (t : T.Section) (hs : s 1 = 1) (ht : t 1 = 1)
    (l : ι → E) (m : ι → E') (hl : ∀ i, S.rightHom (l i) = q i)
    (hm : ∀ i, T.rightHom (m i) = q i)
    (ha : ∀ i, S.conjAct (l i) = T.conjAct (m i))
    (hf : ∀ u : Q, ∀ i : ι,
      s.kernelCoordinate (s u * l i) = t.kernelCoordinate (t u * m i)) :
    Nonempty (E ≃* E') := by
  let e := s.coordinateEquiv.symm.trans t.coordinateEquiv
  have he (n : N) (u : Q) : e (s.coordinateEquiv (n, u)) = t.coordinateEquiv (n, u) := by
    simp [e]
  have hfix (n : N) : e (S.inl n) = T.inl n := by
    have h := he n (1 : Q)
    change e (S.inl n * s 1) = T.inl n * t 1 at h
    simpa only [hs, ht, mul_one] using h
  have hgen (x : E) (i : ι) : e (x * l i) = e x * m i := by
    obtain ⟨⟨k, u⟩, rfl⟩ := s.coordinateEquiv.surjective x
    rw [coordinateEquiv_mul_lift, he, hl, hf u i, he, coordinateEquiv_mul_lift, hm]
  have hword (w : FreeGroup ι) : ∀ x : E,
      e (x * FreeGroup.lift l w) = e x * FreeGroup.lift m w := by
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · intro x
      simp
    · intro i x
      simpa only [FreeGroup.lift_apply_of] using hgen x i
    · intro i _ x
      rw [map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      have h := hgen (x * (l i)⁻¹) i
      rw [mul_assoc, inv_mul_cancel, mul_one] at h
      exact eq_mul_inv_of_mul_eq h.symm
    · intro v w hv hw x
      rw [map_mul (FreeGroup.lift l), map_mul (FreeGroup.lift m), ← mul_assoc, hw, hv, mul_assoc]
  have heval : S.conjAct.comp (FreeGroup.lift l) = T.conjAct.comp (FreeGroup.lift m) := by
    apply FreeGroup.lift.symm.injective
    funext i
    simpa only [FreeGroup.lift_symm_apply, Function.comp_apply, MonoidHom.comp_apply,
      FreeGroup.lift_apply_of] using ha i
  have hdecomp (x : E) : ∃ n : N, ∃ w : FreeGroup ι, x = S.inl n * FreeGroup.lift l w := by
    let word := generatorWord q hq
    let s₀ := sectionOfGeneratorLifts S q word (lift_generatorWord q hq) l hl
    obtain ⟨⟨n, u⟩, rfl⟩ := s₀.coordinateEquiv.surjective x
    exact ⟨n, word u, rfl⟩
  have hinl (x : E) (n : N) : e (x * S.inl n) = e x * T.inl n := by
    obtain ⟨k, w, rfl⟩ := hdecomp x
    have hact : S.conjAct (FreeGroup.lift l w) = T.conjAct (FreeGroup.lift m w) :=
      DFunLike.congr_fun heval w
    calc
      e ((S.inl k * FreeGroup.lift l w) * S.inl n) =
          e (S.inl (k * S.conjAct (FreeGroup.lift l w) n) * FreeGroup.lift l w) := by
        apply congrArg e
        rw [map_mul, S.inl_conjAct_comm]
        group
      _ = T.inl (k * T.conjAct (FreeGroup.lift m w) n) * FreeGroup.lift m w := by
        rw [hword, hfix, hact]
      _ = (T.inl k * FreeGroup.lift m w) * T.inl n := by
        rw [map_mul, T.inl_conjAct_comm]
        group
      _ = e (S.inl k * FreeGroup.lift l w) * T.inl n := by rw [hword, hfix]
  refine ⟨{ e with map_mul' := ?_ }⟩
  intro x y
  obtain ⟨n, w, rfl⟩ := hdecomp y
  calc
    e (x * (S.inl n * FreeGroup.lift l w)) = e ((x * S.inl n) * FreeGroup.lift l w) := by
      rw [mul_assoc]
    _ = (e x * T.inl n) * FreeGroup.lift m w := by rw [hword, hinl]
    _ = e x * e (S.inl n * FreeGroup.lift l w) := by rw [hword, hfix, mul_assoc]

end Erdos1160.GroupExtension

/-- info: 'Erdos1160.GroupExtension.mulEquiv_of_same_normalized_generator_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.GroupExtension.mulEquiv_of_same_normalized_generator_data
