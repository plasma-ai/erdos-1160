module

public import Erdos1160.HigmanQuadraticAction
public import Erdos1160.BinaryTernaryOrbitBasis
import Erdos1160.HigmanExtension
import Erdos1160.HigmanSquareClosure
import Erdos1160.SquareClosureTransport
import all Erdos1160.FrattiniSquareParent
import all Erdos1160.BinaryTernaryInverterSplit
import Mathlib.LinearAlgebra.Basis.Bilinear

/-! # Quadratic maps on a fully moving ternary quotient -/

@[expose] public section

namespace Erdos1160

/-- Every even-dimensional binary coordinate space admits a cube-one rotation
with trivial fixed space. -/
theorem exists_fixedFree_binary_cube_one (x : ℕ) :
    ∃ a : (Fin (2 * x) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * x) → ZMod 2),
      a ^ 3 = 1 ∧ ∀ v, a v = v → v = 0 := by
  let W := Fin x → ZMod 2
  let r : (W × W) ≃ₗ[ZMod 2] (W × W) :=
    { toFun := fun p => (p.2, p.1 + p.2)
      invFun := fun p => (p.2 - p.1, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      map_add' := fun p q => Prod.ext rfl (by
        change (p.1 + q.1) + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2)
        ac_rfl)
      map_smul' := fun c p => Prod.ext rfl (by change c • p.1 + c • p.2 = c • (p.1 + p.2); rw [smul_add]) }
  have hsum (u v : W) : v + (u + v) = u := by
    rw [add_left_comm v u v, binary_add_self, add_zero]
  have hr (p : W × W) : r (r (r p)) = p := by
    change (p.2 + (p.1 + p.2), (p.1 + p.2) + (p.2 + (p.1 + p.2))) = p
    rw [hsum]
    exact Prod.ext rfl (by rw [add_comm p.1 p.2, add_assoc, binary_add_self, add_zero])
  have hf (p : W × W) (hp : r p = p) : p = 0 := by
    have h₁ : p.2 = p.1 := congrArg Prod.fst hp
    have h₂ : p.1 + p.2 = p.2 := congrArg Prod.snd hp
    have hz : p.1 = 0 := add_right_cancel (h₂.trans (zero_add p.2).symm)
    exact Prod.ext hz (h₁.trans hz)
  let i : Fin x ⊕ Fin x ≃ Fin (2 * x) := finSumFinEquiv.trans (finCongr (by omega))
  let e := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) i).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin x) (Fin x) (ZMod 2) (ZMod 2))
  let a := e.trans (r.trans e.symm)
  have he (v : Fin (2 * x) → ZMod 2) : e (a v) = r (e v) := e.apply_symm_apply _
  refine ⟨a, ?_, fun v hv => ?_⟩
  · apply LinearEquiv.ext
    intro v
    simp only [pow_succ', pow_zero, mul_one, LinearEquiv.mul_apply, binary_equiv_one_apply]
    apply e.injective
    rw [he, he, he, hr]
  · apply e.injective
    rw [map_zero]
    exact hf _ ((he v).symm.trans (congrArg e hv))

end Erdos1160

namespace Erdos1160.Higman

open QuadraticMap

/-- A rotation-invariant quadratic map with trivial action on its target is
determined by the polar pairing between an orbit basis and its rotated copy. -/
theorem card_fixedTarget_quadraticMaps_le {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hfree : ∀ v : V, a v = v → v = 0)
    {x : ℕ} (hx : Module.finrank (ZMod 2) V = 2 * x) :
    Nat.card {Q : QuadraticMap (ZMod 2) V W // ∀ v, Q (a v) = Q v} ≤
      Nat.card W ^ (x * x) := by
  obtain ⟨b, hb⟩ := exists_binary_ternary_orbit_basis a ha hfree hx
  let u (i : Fin x) := b (i, 0)
  let v (i : Fin x) := b (i, 1)
  let F := {Q : QuadraticMap (ZMod 2) V W // ∀ y, Q (a y) = Q y}
  have hab (y : V) : a (a y) = y + a y := by
    have ht : y + a y + a (a y) = 0 := hfree _ (by
      rw [map_add, map_add, ternary_cube_apply ha]
      ac_rfl)
    exact ((eq_neg_of_add_eq_zero_left ht).trans
      (eq_neg_of_add_eq_zero_left (binary_add_self (a (a y)))).symm).symm
  have hu (i : Fin x) : a (u i) = v i := (hb i).symm
  have hv (i : Fin x) : a (v i) = u i + v i := (congrArg a (hu i).symm).trans
    ((hab (u i)).trans (congrArg (u i + ·) (hu i)))
  have hp (Q : F) (y z : V) : polar Q.val (a y) (a z) = polar Q.val y z := by
    simp only [polar, ← map_add, Q.property]
  have hdiag (Q : F) (i : Fin x) : Q.val (u i) = polar Q.val (u i) (v i) := by
    have h₁ : Q.val (v i) = Q.val (u i) := (congrArg Q.val (hu i).symm).trans (Q.property _)
    have h₂ : Q.val (u i + v i) = Q.val (u i) :=
      ((congrArg Q.val (hv i).symm).trans (Q.property _)).trans h₁
    rw [polar, h₂, h₁, sub_self, zero_sub]
    exact eq_neg_of_add_eq_zero_left (binary_add_self _)
  have hvv (Q : F) (i j : Fin x) : polar Q.val (v i) (v j) = polar Q.val (u i) (u j) := by
    simpa only [hu] using hp Q (u i) (u j)
  have huu (Q : F) (i j : Fin x) :
      polar Q.val (u i) (u j) = polar Q.val (u i) (v j) + polar Q.val (u j) (v i) := by
    have h := hp Q (u i) (v j)
    rw [hu, hv, polar_add_right, hvv, polar_comm Q.val (v i) (u j)] at h
    rw [← h, add_comm (polar Q.val (u j) (v i)), add_assoc, binary_add_self, add_zero]
  let code (Q : F) (p : Fin x × Fin x) := polar Q.val (u p.1) (v p.2)
  have hinj : Function.Injective code := by
    intro Q R he
    have hcode (i j : Fin x) : polar Q.val (u i) (v j) = polar R.val (u i) (v j) :=
      congrFun he (i, j)
    have hq (i : Fin x × Fin 2) : Q.val (b i) = R.val (b i) := by
      obtain ⟨i, j⟩ := i
      fin_cases j
      · exact (hdiag Q i).trans ((hcode i i).trans (hdiag R i).symm)
      · change Q.val (v i) = R.val (v i)
        rw [← hu, Q.property, R.property, hdiag Q, hdiag R, hcode]
    have hpol (i j : Fin x × Fin 2) : polar Q.val (b i) (b j) = polar R.val (b i) (b j) := by
      obtain ⟨i, i'⟩ := i
      obtain ⟨j, j'⟩ := j
      fin_cases i' <;> fin_cases j'
      · change polar Q.val (u i) (u j) = polar R.val (u i) (u j)
        rw [huu Q, huu R, hcode, hcode]
      · exact hcode i j
      · change polar Q.val (v i) (u j) = polar R.val (v i) (u j)
        rw [polar_comm Q.val, polar_comm R.val, hcode]
      · change polar Q.val (v i) (v j) = polar R.val (v i) (v j)
        rw [hvv Q, hvv R, huu Q, huu R, hcode, hcode]
    classical
    let : LinearOrder (Fin x × Fin 2) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
    have hb' : Q.val.toBilin b = R.val.toBilin b := by
      apply LinearMap.ext_basis b b
      intro i j
      rw [toBilin_apply, toBilin_apply, hq, hpol]
    apply Subtype.ext
    exact (toQuadraticMap_toBilin Q.val b).symm.trans
      ((congrArg LinearMap.BilinMap.toQuadraticMap hb').trans (toQuadraticMap_toBilin R.val b))
  simpa only [Nat.card_fun, Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective code hinj


/-- Spanning quadratic coefficient families invariant under the given rotation. -/
abbrev FixedTargetQuadraticFamilies {d : ℕ} (a : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ℕ) : Type :=
  {b : Idx d → Fin w → ZMod 2 // Spans b ∧ ∀ v, quad b (a v) = quad b v}

/-- At most `2^(w*x*x)` spanning coordinate families are needed for a fixed target
of dimension `w` and a fully moving source of dimension `2*x`. -/
theorem card_fixedTargetQuadraticFamilies_le {x w : ℕ}
    (a : (Fin (2 * x) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * x) → ZMod 2))
    (ha : a ^ 3 = 1) (hfree : ∀ v, a v = v → v = 0) :
    Nat.card (FixedTargetQuadraticFamilies a w) ≤ 2 ^ (w * x * x) := by
  let F := {Q : QuadraticMap (ZMod 2) (Fin (2 * x) → ZMod 2) (Fin w → ZMod 2) //
    ∀ v, Q (a v) = Q v}
  let : Finite F := Finite.of_injective (fun Q : F => (Q.val : (Fin (2 * x) → ZMod 2) → Fin w → ZMod 2))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  let code (b : FixedTargetQuadraticFamilies a w) : F :=
    ⟨(betaBilin b.val).toQuadraticMap, b.property.2⟩
  have hinj : Function.Injective code := by
    intro b c he
    apply Subtype.ext
    have hq : quad b.val = quad c.val :=
      funext fun v => congrArg (fun Q => Q.val v) he
    rw [← decode_quad b.val, ← decode_quad c.val, hq]
  have hcard := card_fixedTarget_quadraticMaps_le (W := Fin w → ZMod 2) a ha hfree
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, ← mul_assoc] at hcard
  exact (Nat.card_le_card_of_injective code hinj).trans hcard

/-- Matching coordinates on the quotient and on the central, pointwise-fixed
Frattini subgroup give a spanning invariant model that respects the rotation. -/
theorem exists_fixedTargetQuadraticModel {M : Type*} [Group M] [Finite M]
    (hM : IsPGroup 2 M) (r : MulAut M) (hr : ∀ x ∈ frattini M, r x = x)
    (hC : frattini M ≤ Subgroup.center M) {d w : ℕ}
    (a : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (e : M ⧸ frattini M ≃* Multiplicative (Fin d → ZMod 2))
    (c : frattini M ≃* Multiplicative (Fin w → ZMod 2))
    (he : ∀ x : M, (e (QuotientGroup.mk (r x))).toAdd = a (e (QuotientGroup.mk x)).toAdd) :
    ∃ b : FixedTargetQuadraticFamilies a w, ∃ u : HG b.val ≃* M,
      ∀ x : HG b.val, (u.symm (r (u x))).v = a x.v := by
  let π := e.toMonoidHom.comp (QuotientGroup.mk' (frattini M))
  let ι := (frattini M).subtype.comp c.symm.toMonoidHom
  have hπ : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hι : Function.Injective ι := Subtype.coe_injective.comp c.symm.injective
  have hker : π.ker = frattini M := by
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hR : ι.range = frattini M := by
    rw [MonoidHom.range_comp, c.symm.toMonoidHom.range_eq_top.mpr c.symm.surjective,
      Subgroup.map_top, (frattini M).range_subtype]
  obtain ⟨b, u, hu, h0⟩ := exists_higman_coordinates_of_central_extension_with_projection
    π ι hπ hι (hR.trans hker.symm) (hker.symm ▸ hC)
  have hbS : Spans b := by
    apply spans_of_square_closure
    intro t
    apply (mulEquiv_mem_square_closure_iff u ⟨0, t⟩).mp
    rw [← frattini_eq_square_closure hM, h0, ← hR]
    exact ⟨Multiplicative.ofAdd t, rfl⟩
  let s := (MulAut.congr u.symm) r
  have hs (x : HG b) : (s x).v = a x.v := by
    have hsπ := he (u x)
    change (π (r (u x))).toAdd = a (π (u x)).toAdd at hsπ
    rw [hu] at hsπ
    exact (congrArg Multiplicative.toAdd
      ((hu (s x)).symm.trans (congrArg π (u.apply_symm_apply (r (u x)))))).trans hsπ
  have hs0 (t : Fin w → ZMod 2) : s ⟨0, t⟩ = ⟨0, t⟩ := by
    change u.symm (r (u ⟨0, t⟩)) = _
    rw [hr _ (by rw [h0, ← hR]; exact ⟨Multiplicative.ofAdd t, rfl⟩), u.symm_apply_apply]
  have hbQ (v : Fin d → ZMod 2) : quad b (a v) = quad b v := by
    rw [← hs (⟨v, 0⟩ : HG b), ← sq_w, ← map_pow, sq_mk, hs0]
  exact ⟨⟨b, hbS, hbQ⟩, u, hs⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_fixedTarget_quadraticMaps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_fixedTarget_quadraticMaps_le


/-- info: 'Erdos1160.exists_fixedFree_binary_cube_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_fixedFree_binary_cube_one

/-- info: 'Erdos1160.Higman.card_fixedTargetQuadraticFamilies_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_fixedTargetQuadraticFamilies_le

/-- info: 'Erdos1160.Higman.exists_fixedTargetQuadraticModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_fixedTargetQuadraticModel
