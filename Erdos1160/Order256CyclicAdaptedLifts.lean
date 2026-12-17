module

public import Erdos1160.RankSixElementaryCyclicAction
import Erdos1160.BinaryActionNormalize
import Erdos1160.BinaryTernaryMovingBasisFour
import Erdos1160.OrderThirtyTwoFrattiniInverters
import Erdos1160.OrderThreeCyclicFourFrattini
import Erdos1160.RankSevenFrattiniAction
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection

/-!
# A rotation-adapted chart for a cyclic order-four Frattini kernel

Two fixed coordinates contain the active conjugation coordinate. The
complementary four coordinates form two pairs of consecutive rotation vectors.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private theorem cyclicFour_inv_ne_one : MulEquiv.inv (Multiplicative (ZMod 4)) ≠ 1 := by
  intro h
  have h' := congrArg (fun b : MulAut (Multiplicative (ZMod 4)) => b (Multiplicative.ofAdd 1)) h
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd 1) h'

private theorem cyclicFour_aut_eq_inv_of_ne_one (b : MulAut (Multiplicative (ZMod 4)))
    (hb : b ≠ 1) : b = MulEquiv.inv (Multiplicative (ZMod 4)) := by
  obtain ⟨v, _, hv⟩ := (Nat.card_eq_two_iff' (1 : MulAut (Multiplicative (ZMod 4)))).mp
    card_cyclicFour_mulAut
  exact (hv b hb).trans (hv _ cyclicFour_inv_ne_one).symm

private theorem exists_rotation_adapted_chart_basis {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1) (f : V →ₗ[ZMod 2] ZMod 2)
    (hf : Function.Surjective f) (hfα : ∀ v, f (α v) = f v)
    (hF : Module.finrank (ZMod 2) (ternaryFixed α) = 2)
    (hM : Module.finrank (ZMod 2) (ternaryMoving α) = 4) :
    ∃ b : Module.Basis (Fin 6) (ZMod 2) V,
      f (b 0) = 1 ∧ (∀ i ≠ 0, f (b i) = 0) ∧
      α (b 0) = b 0 ∧ α (b 1) = b 1 ∧ α (b 2) = b 3 ∧ α (b 4) = b 5 := by
  classical
  let F := ternaryFixed α
  let M := ternaryMoving α
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have hsum := ternaryFixed_isCompl_moving α hα
  have hmZero (v : M) : f (v : V) = 0 := by
    have hv : (v : V) + α v + α (α v) = 0 := v.property
    have hv' := congrArg f hv
    simpa only [map_add, map_zero, hfα, CharTwo.add_self_eq_zero, zero_add] using hv'
  have hFsur : Function.Surjective (f.comp F.subtype) := by
    intro z
    obtain ⟨v, hv⟩ := hf z
    have hmem : v ∈ F ⊔ M := hsum.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
    refine ⟨⟨x, hx⟩, ?_⟩
    change f x = z
    rwa [map_add, hmZero ⟨y, hy⟩, add_zero] at hv
  let eF := (Module.finBasisOfFinrankEq (ZMod 2) F hF).equivFun.symm
  let g := (f.comp F.subtype).comp eF.toLinearMap
  have hg : Function.Surjective g := hFsur.comp eF.surjective
  obtain ⟨vF, hvF⟩ := exists_binary_linear_first_coordinate 1 g hg
  let bF := (Pi.basisFun (ZMod 2) (Fin 2)).map (vF.trans eF)
  have hbf (i : Fin 2) : f (bF i : V) = (Pi.single i (1 : ZMod 2) : Fin 2 → ZMod 2) 0 := by
    change f ((eF (vF (Pi.basisFun (ZMod 2) (Fin 2) i))) : V) = _
    rw [Pi.basisFun_apply]
    exact hvF _
  obtain ⟨bM, hbM₀, hbM₂⟩ := exists_ternaryMovingRotation_basis_fin_four α hα hM
  let b : Module.Basis (Fin 6) (ZMod 2) V :=
    ((bF.prod bM).map (Submodule.prodEquivOfIsCompl F M hsum)).reindex finSumFinEquiv
  have hleft (i : Fin 2) : b (Fin.castAdd 4 i) = (bF i : V) := by
    unfold b
    rw [← finSumFinEquiv_apply_left, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
  have hright (i : Fin 4) : b (Fin.natAdd 2 i) = (bM i : V) := by
    unfold b
    rw [← finSumFinEquiv_apply_right, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
      Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
  have hb₀ : b 0 = (bF 0 : V) := hleft 0
  have hb₁ : b 1 = (bF 1 : V) := hleft 1
  have hb₂ : b 2 = (bM 0 : V) := hright 0
  have hb₃ : b 3 = (bM 1 : V) := hright 1
  have hb₄ : b 4 = (bM 2 : V) := hright 2
  have hb₅ : b 5 = (bM 3 : V) := hright 3
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb₀, hbf, Pi.single_eq_same]
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · change f (b 1) = 0
      rw [hb₁, hbf, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · change f (b 2) = 0
      rw [hb₂, hmZero]
    · change f (b 3) = 0
      rw [hb₃, hmZero]
    · change f (b 4) = 0
      rw [hb₄, hmZero]
    · change f (b 5) = 0
      rw [hb₅, hmZero]
  · rw [hb₀]
    exact (mem_ternaryFixed_iff α _).mp (bF 0).property
  · rw [hb₁]
    exact (mem_ternaryFixed_iff α _).mp (bF 1).property
  · rw [hb₂, hb₃]
    simpa only [coe_ternaryMovingRotation_apply] using
      congrArg (fun x : M => (x : V)) hbM₀
  · rw [hb₄, hb₅]
    simpa only [coe_ternaryMovingRotation_apply] using
      congrArg (fun x : M => (x : V)) hbM₂

/-- A cyclic noncentral Frattini kernel with sixteen rotation-fixed elements
has two fixed binary lifts and two pairs of consecutive rotation lifts. -/
theorem exists_order256_sixteen_fixed_cyclic_adapted_lifts
    (P : FiniteGrp.{0}) (hP : Nat.card P = 256) (hr : Group.rank P = 6)
    (u : frattini P ≃* Multiplicative (ZMod 4)) (hn : ¬ frattini P ≤ center P)
    (a : MulAut P) (ha : orderOf a = 3) (hF : Nat.card {x : P // a x = x} = 16) :
    ∃ (S : GroupExtension (Multiplicative (ZMod 4)) P RankSixBinaryQuotient) (x : Fin 6 → P),
      (∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      S.conjAct (x 0) = MulEquiv.inv (Multiplicative (ZMod 4)) ∧
      (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
      a (x 0) = x 0 ∧ a (x 1) = x 1 ∧ a (x 2) = x 3 ∧ a (x 4) = x 5 ∧
      ∀ z, a (S.inl z) = S.inl z := by
  classical
  let V := Fin 6 → ZMod 2
  let U := Multiplicative (ZMod 4)
  let q := QuotientGroup.mk' (frattini P)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
  obtain ⟨e₀⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← hr]
    exact e₀
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  let A := frattiniQuotientMulAut P a
  let α := binaryMulAutLinearEquiv V (MulAut.congr e A)
  have hA : A ^ 3 = 1 := by
    change frattiniQuotientMulAut P a ^ 3 = 1
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hα : α ^ 3 = 1 := by
    change (binaryMulAutLinearEquiv V (MulAut.congr e A)) ^ 3 = 1
    rw [← map_pow, ← map_pow, hA, map_one, map_one]
  have hαcoord (x : P) :
      S.rightHom (a x) = Multiplicative.ofAdd (α (S.rightHom x).toAdd) := by
    change e (A (q x)) = e (A (e.symm (e (q x))))
    rw [e.symm_apply_apply]
  have hαlift {v : V} (hv : α v = v) :
      ∃ x : P, S.rightHom x = Multiplicative.ofAdd v ∧ a x = x := by
    let w := e.symm (Multiplicative.ofAdd v)
    have hw : A w = w := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact congrArg Multiplicative.ofAdd hv
    obtain ⟨x, hx, ha'⟩ := exists_frattini_fixed_lift hp a ha w hw
    refine ⟨x, ?_, ha'⟩
    change e (q x) = _
    rw [hx, e.apply_symm_apply]
  have hinl (z : U) : a (S.inl z) = S.inl z :=
    rotation_fixes_cyclicFour_frattini u a ha (u.symm z)
  have hconj (x : P) : S.conjAct (a x) = S.conjAct x := by
    apply MulEquiv.ext
    intro z
    apply S.inl_injective
    rw [S.inl_conjAct_comm (e := a x)]
    have ht := congrArg a (S.inl_conjAct_comm (e := x) (n := z))
    simpa only [hinl, map_mul, map_inv] using ht.symm
  have hnc : ∃ x : P, S.conjAct x ≠ 1 := by
    by_contra! hc
    apply hn
    intro z hz
    let w := u ⟨z, hz⟩
    have hw : S.inl w = z := congrArg Subtype.val (u.symm_apply_apply ⟨z, hz⟩)
    apply mem_center_iff.mpr
    intro x
    have ht := S.inl_conjAct_comm (e := x) (n := w)
    rw [hc x, MulAut.one_apply, hw] at ht
    exact (eq_mul_inv_iff_mul_eq.mp ht).symm
  let m : MulAut U ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq card_cyclicFour_mulAut (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let ψ := m.toMonoidHom.comp S.quotientActionOfCommKernel
  let f : V →ₗ[ZMod 2] ZMod 2 := (AddMonoidHom.toMultiplicative.symm ψ).toZModLinearMap 2
  have hact (x : P) : m (S.conjAct x) = Multiplicative.ofAdd (f (S.rightHom x).toAdd) := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    rfl
  have hfs : Function.Surjective f := by
    obtain ⟨x, hx⟩ := hnc
    have hf₁ : f (S.rightHom x).toAdd ≠ 0 := by
      intro hz
      apply hx
      apply m.injective
      rw [hact, hz, map_one]
      rfl
    intro z
    rcases Higman.zmod_two_cases z with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨(S.rightHom x).toAdd, (Higman.zmod_two_cases _).resolve_left hf₁⟩
  have hfa (v : V) : f (α v) = f v := by
    obtain ⟨x, hx⟩ := S.rightHom_surjective (Multiplicative.ofAdd v)
    apply Multiplicative.ofAdd.injective
    have hy := (hact (a x)).symm.trans ((congrArg m (hconj x)).trans (hact x))
    rwa [hαcoord, hx] at hy
  have hFq := card_binary_frattini_fixed_eq a e
  change Nat.card {x : P ⧸ frattini P // A x = x} = Nat.card (ternaryFixed α) at hFq
  have hfixΦ : Nat.card {x : frattini P // a (x : P) = (x : P)} = 4 := by
    let k : {x : frattini P // a (x : P) = (x : P)} ≃ frattini P :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, rotation_fixes_cyclicFour_frattini u a ha x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr k, Nat.card_congr u.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hfixdim : Module.finrank (ZMod 2) (ternaryFixed α) = 2 := by
    have hh := card_frattini_fixed_eq_mul hp a ha
    rw [hF, hfixΦ, hFq, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hh
    apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hh.symm
  have hmovdim : Module.finrank (ZMod 2) (ternaryMoving α) = 4 := by
    have hh := ternaryFixed_finrank_add_moving α hα
    have hdim : Module.finrank (ZMod 2) V = 6 := by simp [V, Module.finrank_fintype_fun_eq_card]
    rw [hfixdim, hdim] at hh
    omega
  obtain ⟨b, hb₀, hbP, hbA₀, hbA₁, hbA₂, hbA₄⟩ :=
    exists_rotation_adapted_chart_basis α hα f hfs hfa hfixdim hmovdim
  obtain ⟨x₀, hx₀, ha₀⟩ := hαlift hbA₀
  obtain ⟨x₁, hx₁, ha₁⟩ := hαlift hbA₁
  obtain ⟨x₂, hx₂⟩ := S.rightHom_surjective (Multiplicative.ofAdd (b 2))
  obtain ⟨x₄, hx₄⟩ := S.rightHom_surjective (Multiplicative.ofAdd (b 4))
  let x : Fin 6 → P := ![x₀, x₁, x₂, a x₂, x₄, a x₄]
  have hx₃ : S.rightHom (a x₂) = Multiplicative.ofAdd (b 3) := by
    rw [hαcoord, hx₂, toAdd_ofAdd, hbA₂]
  have hx₅ : S.rightHom (a x₄) = Multiplicative.ofAdd (b 5) := by
    rw [hαcoord, hx₄, toAdd_ofAdd, hbA₄]
  have hx (i : Fin 6) : S.rightHom (x i) = Multiplicative.ofAdd (b i) := by
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
    · exact hx₅
  let T := remarkExtensionQuotient S b.equivFun.toAddEquiv.toMultiplicative
  refine ⟨T, x, ?_, ?_, ?_, ha₀, ha₁, rfl, rfl, hinl⟩
  · intro i
    change Multiplicative.ofAdd (b.equivFun (S.rightHom (x i)).toAdd) = _
    rw [hx, toAdd_ofAdd, Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_eq_pi_single]
  · rw [remarkExtensionQuotient_conjAct]
    apply cyclicFour_aut_eq_inv_of_ne_one
    intro hz
    have he := hact (x 0)
    rw [hx, toAdd_ofAdd, hb₀, hz, map_one] at he
    exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) he
  · intro i hi
    rw [remarkExtensionQuotient_conjAct]
    apply m.injective
    rw [map_one, hact, hx, toAdd_ofAdd, hbP i hi]
    rfl

end Erdos1160

/-- info: 'Erdos1160.exists_order256_sixteen_fixed_cyclic_adapted_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order256_sixteen_fixed_cyclic_adapted_lifts
