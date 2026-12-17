module

public import Erdos1160.AbelianExtensionTransfer
public import Erdos1160.NormalPrime
import Mathlib.Tactic.Group

/-!
# Comparing order-three kernel actions over a normal restriction

An equivalence on the restriction identifies the two conjugations induced by a
quotient element, up to an automorphism over the restricted quotient. If their
actions on the kernel differ, that automorphism inverts the kernel.
-/

@[expose] public section

namespace GroupExtension

open Erdos1160

private theorem cyclic_three_mulAut_eq_inv_of_ne_one (a : MulAut (CyclicPrime 3))
    (ha : a ≠ 1) : a = MulEquiv.inv (CyclicPrime 3) := by
  have hcard : Nat.card (MulAut (CyclicPrime 3)) = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  have hnot : (MulEquiv.inv (CyclicPrime 3) : MulAut (CyclicPrime 3)) ≠ 1 := by
    intro h
    have he := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
    exact (by decide : (-(1 : ZMod 3)) ≠ 1) (congrArg Multiplicative.toAdd he)
  obtain ⟨b, _, hb⟩ := (Nat.card_eq_two_iff' (1 : MulAut (CyclicPrime 3))).mp hcard
  exact (hb a ha).trans (hb (MulEquiv.inv (CyclicPrime 3)) hnot).symm

/-- Two extensions with equivalent normal restrictions and different quotient actions
induce an automorphism of the first restriction that inverts its kernel and fixes its quotient. -/
theorem exists_restrict_aut_inv_of_quotientAction_ne {E F Q : Type*} [Group E] [Group F]
    [Group Q] (S : GroupExtension (CyclicPrime 3) E Q)
    (T : GroupExtension (CyclicPrime 3) F Q) (P : Subgroup Q) [P.Normal]
    (e : (S.restrict P).Equiv (T.restrict P)) (h : S.quotientAction ≠ T.quotientAction) :
    ∃ u : MulAut (P.comap S.rightHom),
      (∀ x, (S.restrict P).rightHom (u x) = (S.restrict P).rightHom x) ∧
        ∀ n, u ((S.restrict P).inl n) = (S.restrict P).inl n⁻¹ := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : Q, S.quotientAction q ≠ T.quotientAction q := by
    by_contra! he
    exact h (MonoidHom.ext he)
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  obtain ⟨y, hy⟩ := T.rightHom_surjective q
  let A : MulAut (P.comap S.rightHom) := MulAut.conjNormal x
  let B : MulAut (P.comap T.rightHom) := MulAut.conjNormal y⁻¹
  have hAq (z : P.comap S.rightHom) :
      ((S.restrict P).rightHom (A z) : Q) = q * (S.restrict P).rightHom z * q⁻¹ := by
    simp only [restrict_rightHom_coe, A, MulAut.conjNormal_apply, map_mul, map_inv, hx]
  have hBq (z : P.comap T.rightHom) :
      ((T.restrict P).rightHom (B z) : Q) = q⁻¹ * (T.restrict P).rightHom z * q := by
    simp only [restrict_rightHom_coe, B, map_inv, MulAut.conjNormal_inv_apply, map_mul, hy]
  have hAinl (n : CyclicPrime 3) :
      A ((S.restrict P).inl n) = (S.restrict P).inl (S.quotientAction q n) := by
    apply Subtype.ext
    simp only [A, MulAut.conjNormal_apply, restrict_inl_coe, ← hx, S.quotientAction_apply,
      S.inl_conjAct_comm]
  have hBinl (n : CyclicPrime 3) :
      B ((T.restrict P).inl n) = (T.restrict P).inl ((T.quotientAction q)⁻¹ n) := by
    apply Subtype.ext
    simp only [B, MulAut.conjNormal_apply, restrict_inl_coe, ← hy, ← map_inv,
      T.quotientAction_apply, T.inl_conjAct_comm]
  let u := A.trans (e.toMulEquiv.trans (B.trans e.symm.toMulEquiv))
  refine ⟨u, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change ((S.restrict P).rightHom (e.symm (B (e (A z)))) : Q) = _
    rw [e.symm.rightHom_map, hBq, e.rightHom_map, hAq]
    group
  · intro n
    change e.symm (B (e (A ((S.restrict P).inl n)))) = _
    rw [hAinl, e.map_inl, hBinl, e.symm.map_inl]
    let d := (T.quotientAction q)⁻¹ * S.quotientAction q
    have hd : d ≠ 1 := fun hd => hq (inv_mul_eq_one.mp hd).symm
    exact congrArg (fun f : MulAut (CyclicPrime 3) => (S.restrict P).inl (f n))
      (cyclic_three_mulAut_eq_inv_of_ne_one d hd)

/--
info: 'GroupExtension.exists_restrict_aut_inv_of_quotientAction_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_restrict_aut_inv_of_quotientAction_ne

end GroupExtension
