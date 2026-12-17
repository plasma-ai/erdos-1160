module

public import Erdos1160.BinaryTernaryOrbitBasis
public import Erdos1160.PointwiseFrattiniRotationCentralizer
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import all Erdos1160.BinaryTernaryInverterSplit

/-!
# Rank-five Frattini lifts from rotation differences

When the rotation fixes the Frattini subgroup pointwise, a difference
between an element and its image centralizes that subgroup. Two such
differences lift the seeds of the moving planes without a kernel error
in their cyclic product.
-/

@[expose] public section

namespace Erdos1160

private theorem commute_fixed_div_rotation_of_quotient_commute {P : Type*} [Group P]
    (a : MulAut P) (hpoint : ∀ z : frattini P, a (z : P) = z)
    (f t : P) (hf : a f = f)
    (hqt : Commute (QuotientGroup.mk' (frattini P) f) (QuotientGroup.mk' (frattini P) t)) :
    Commute f (t / a t) := by
  let q := QuotientGroup.mk' (frattini P)
  let y := f * t * f⁻¹
  have hqy : q y = q t := by
    change q (f * t * f⁻¹) = q t
    rw [map_mul, map_mul, map_inv, hqt.eq, mul_assoc, mul_inv_cancel, mul_one]
  let z : frattini P := ⟨y / t, QuotientGroup.eq_iff_div_mem.mp hqy⟩
  have hy : (z : P) * t = y := div_mul_cancel y t
  have hcomm := commute_div_rotation_of_pointwise_frattini a hpoint t z
  have heq : f * (t / a t) * f⁻¹ = t / a t := calc
    _ = y / a y := by
      change f * (t / a t) * f⁻¹ = (f * t * f⁻¹) / a (f * t * f⁻¹)
      rw [map_mul, map_mul, map_inv, hf]
      simp only [div_eq_mul_inv]
      group
    _ = ((z : P) * t) / ((z : P) * a t) := by rw [← hy, map_mul, hpoint z]
    _ = (z : P) * (t / a t) * (z : P)⁻¹ := by simp only [div_eq_mul_inv]; group
    _ = _ := by rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  exact mul_inv_eq_iff_eq_mul.mp heq

private theorem moving_rotation_difference {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (α : V ≃ₗ[ZMod 2] V) (w : ternaryMoving α) :
    α (w : V) - α (α (w : V)) = (w : V) := by
  have ht : (w : V) + α (w : V) + α (α (w : V)) = 0 := LinearMap.mem_ker.mp w.property
  apply add_left_cancel (a := (w : V))
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (binary_add_self (α (α (w : V)))),
    ← add_assoc, ht, binary_add_self]

/-- A one-dimensional fixed quotient and two moving planes admit standard
lifts with a fixed generator and two rotation differences. Each moving pair
commutes with the Frattini subgroup and with the fixed generator. -/
theorem exists_frattini_rank_five_lang_lifts {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (a : MulAut P) (ha : orderOf a = 3)
    (hpoint : ∀ z : frattini P, a (z : P) = z)
    (e : P ⧸ frattini P ≃* Multiplicative (Fin 5 → ZMod 2))
    (hm : Module.finrank (ZMod 2) (ternaryMoving
      (binaryMulAutLinearEquiv (Fin 5 → ZMod 2) (MulAut.congr e (frattiniQuotientMulAut P a)))) = 4) :
    ∃ (e' : P ⧸ frattini P ≃* Multiplicative (Fin 5 → ZMod 2)) (f : P) (x : Fin 2 → P),
      a f = f ∧
      (∀ j, x j * a (x j) * a (a (x j)) = 1) ∧
      (∀ j (z : frattini P), Commute (x j) (z : P) ∧ Commute (a (x j)) (z : P)) ∧
      (∀ j, Commute f (x j) ∧ Commute f (a (x j))) ∧
      ∀ i : Fin 5, e' (QuotientGroup.mk' (frattini P) (![f, x 0, a (x 0), x 1, a (x 1)] i)) =
        Multiplicative.ofAdd (Pi.single i 1) := by
  classical
  let V := Fin 5 → ZMod 2
  let q := QuotientGroup.mk' (frattini P)
  let β := frattiniQuotientMulAut P a
  let α := binaryMulAutLinearEquiv V (MulAut.congr e β)
  let p := e.toMonoidHom.comp q
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have ha3 : a ^ 3 = 1 := ha ▸ pow_orderOf_eq_one a
  have hα : α ^ 3 = 1 := by
    dsimp only [α, β]
    rw [← map_pow, ← map_pow, ← map_pow, ha3, map_one, map_one, map_one]
  have hcoord (x : P ⧸ frattini P) : e (β x) = Multiplicative.ofAdd (α (e x).toAdd) := by
    change e (β x) = e (β (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hcoord' (x : P) : (p (a x)).toAdd = α (p x).toAdd :=
    congrArg Multiplicative.toAdd (hcoord (q x))
  let F := ternaryFixed α
  let M := ternaryMoving α
  let ρ := ternaryMovingRotation α hα
  have hdim : Module.finrank (ZMod 2) V = 5 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hsplit : Module.finrank (ZMod 2) F + Module.finrank (ZMod 2) M = 5 :=
    (ternaryFixed_finrank_add_moving α hα).trans hdim
  have hm' : Module.finrank (ZMod 2) M = 4 := hm
  have hfDim : Module.finrank (ZMod 2) F = 1 := by omega
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  let bF := Module.finBasisOfFinrankEq (ZMod 2) F hfDim
  obtain ⟨bM, hbM⟩ := exists_binary_ternary_orbit_basis ρ
    (ternaryMovingRotation_cube α hα) (ternaryMovingRotation_free α hα) (show _ = 2 * 2 from hm')
  let cF := e.symm (Multiplicative.ofAdd (bF 0 : F).val)
  have hcF : β cF = cF := by
    apply e.injective
    rw [hcoord, show e cF = Multiplicative.ofAdd (bF 0 : F).val from e.apply_symm_apply _]
    exact congrArg Multiplicative.ofAdd ((mem_ternaryFixed_iff α _).mp (bF 0).property)
  obtain ⟨f, hfq, hfa⟩ := exists_frattini_fixed_lift hP a ha cF hcF
  have hpF : (p f).toAdd = (bF 0 : F).val := by
    change (e (q f)).toAdd = _
    rw [hfq]
    exact congrArg Multiplicative.toAdd (e.apply_symm_apply _)
  choose t ht using fun j : Fin 2 => hp (Multiplicative.ofAdd (α (bM (j, 0) : M).val))
  let x (j : Fin 2) := t j / a (t j)
  have hpX (j : Fin 2) : (p (x j)).toAdd = (bM (j, 0) : M).val := by
    have ht' : (p (t j)).toAdd = α (bM (j, 0) : M).val :=
      congrArg Multiplicative.toAdd (ht j)
    change (p (t j / a (t j))).toAdd = _
    rw [map_div]
    change (p (t j)).toAdd - (p (a (t j))).toAdd = _
    rw [hcoord', ht']
    exact moving_rotation_difference α (bM (j, 0))
  have hpA (j : Fin 2) : (p (a (x j))).toAdd = (bM (j, 1) : M).val := by
    rw [hcoord', hpX, hbM]
    exact (coe_ternaryMovingRotation_apply α hα (bM (j, 0))).symm
  have hXnorm (j : Fin 2) : x j * a (x j) * a (a (x j)) = 1 := by
    have ht3 : a (a (a (t j))) = t j := by
      have h := DFunLike.congr_fun ha3 (t j)
      change a (a (a (t j))) = t j at h
      exact h
    simp only [x, map_div, ht3]
    simp only [div_eq_mul_inv]
    group
  have hXcentral (j : Fin 2) (z : frattini P) :
      Commute (x j) (z : P) ∧ Commute (a (x j)) (z : P) := by
    refine ⟨(commute_div_rotation_of_pointwise_frattini a hpoint (t j) z).symm, ?_⟩
    simpa only [x, map_div] using
      (commute_div_rotation_of_pointwise_frattini a hpoint (a (t j)) z).symm
  have hFX (j : Fin 2) : Commute f (x j) ∧ Commute f (a (x j)) := by
    have hqt : Commute (q f) (q (t j)) := by
      apply e.injective
      simp only [map_mul]
      exact mul_comm _ _
    have h := commute_fixed_div_rotation_of_quotient_commute a hpoint f (t j) hfa hqt
    refine ⟨h, ?_⟩
    simpa only [MulEquiv.coe_toMonoidHom, hfa] using h.map a.toMonoidHom
  let idx : (Fin 1 ⊕ (Fin 2 × Fin 2)) ≃ Fin 5 :=
    (Equiv.sumCongr (Equiv.refl (Fin 1)) finProdFinEquiv).trans finSumFinEquiv
  let b := ((bF.prod bM).map (Submodule.prodEquivOfIsCompl F M
    (ternaryFixed_isCompl_moving α hα))).reindex idx
  let e' := e.trans b.equivFun.toAddEquiv.toMultiplicative
  let z : (Fin 1 ⊕ (Fin 2 × Fin 2)) → P :=
    Sum.elim (fun _ => f) (fun j => if j.2 = 0 then x j.1 else a (x j.1))
  have hmarked (i : Fin 1 ⊕ (Fin 2 × Fin 2)) : (p (z i)).toAdd = b (idx i) := by
    simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
      Submodule.coe_prodEquivOfIsCompl']
    rcases i with i | ⟨j, k⟩
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa only [z, Sum.elim_inl, Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero, add_zero] using hpF
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simpa only [z, Sum.elim_inr, ite_eq_left (rfl : (0 : Fin 2) = 0), ite_true, Module.Basis.prod_apply_inr_fst,
          Module.Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero, zero_add] using hpX j
      · have hk : (1 : Fin 2) ≠ 0 := by decide
        simpa only [z, Sum.elim_inr, ite_eq_right hk, Module.Basis.prod_apply_inr_fst,
          Module.Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero, zero_add] using hpA j
  refine ⟨e', f, x, hfa, hXnorm, hXcentral, hFX, ?_⟩
  intro i
  have hz : ![f, x 0, a (x 0), x 1, a (x 1)] i = z (idx.symm i) := by
    fin_cases i <;> rfl
  rw [hz]
  apply Multiplicative.toAdd.injective
  change b.equivFun ((p (z (idx.symm i))).toAdd) = Pi.single i 1
  rw [hmarked, Equiv.apply_symm_apply]
  funext j
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

end Erdos1160

/-- info: 'Erdos1160.exists_frattini_rank_five_lang_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_frattini_rank_five_lang_lifts
