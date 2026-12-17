module

public import Erdos1160.HigmanGaussianCard
public import Erdos1160.HigmanLinearAutOrder
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def binaryLinearEquivOfAddAut {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (A : AddAut V) : V ≃ₗ[ZMod 2] V :=
  { A with map_smul' := (A.toAddMonoidHom.toZModLinearMap 2).map_smul }

private theorem binaryLinearAut_card {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] :
    Nat.card (V ≃ₗ[ZMod 2] V) = glCard (Module.finrank (ZMod 2) V) := by
  let e := (Module.finBasis (ZMod 2) V).equivFun
  let W := Fin (Module.finrank (ZMod 2) V) → ZMod 2
  let e₁ : (V ≃ₗ[ZMod 2] V) ≃ (W ≃ₗ[ZMod 2] W) :=
    { toFun := fun A => (e.symm.trans A).trans e
      invFun := fun A => (e.trans A).trans e.symm
      left_inv := fun A => LinearEquiv.ext fun x => by simp
      right_inv := fun A => LinearEquiv.ext fun x => by simp }
  let e₂ : (_ ≃ₗ[ZMod 2] _) ≃ AddAut (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    { toFun := LinearEquiv.toAddEquiv
      invFun := binaryLinearEquivOfAddAut
      left_inv := fun A => LinearEquiv.ext fun _ => rfl
      right_inv := fun A => AddEquiv.ext fun _ => rfl }
  exact (Nat.card_congr (e₁.trans e₂)).trans (card_addAut_eq_glCard _)

/-- For a prescribed subspace of dimension `f`, the automorphisms fixing it
pointwise are bounded by `2^(f*r) * |GL(r,2)|`, where `r` is its codimension. -/
theorem card_pointwise_fixedSubspace_le {d : ℕ} (F : Submodule (ZMod 2) (Fin d → ZMod 2)) :
    let f := Module.finrank (ZMod 2) F
    Nat.card {A : AddAut (Fin d → ZMod 2) // ∀ x : F, A x = x.val} ≤
      2 ^ (f * (d - f)) * glCard (d - f) := by
  classical
  obtain ⟨T, hT⟩ := F.exists_isCompl
  let e := F.prodEquivOfIsCompl T hT
  let S := {A : AddAut (Fin d → ZMod 2) // ∀ x : F, A x = x.val}
  let transform (A : S) := (e.trans (binaryLinearEquivOfAddAut A.val)).trans e.symm
  have hleft (A : S) (x : F) : transform A (x, 0) = (x, 0) := by
    change e.symm (A.val (e (x, 0))) = (x, 0)
    have hx : e (x, 0) = x.val := by simp [e]
    rw [hx, A.property x, Submodule.prodEquivOfIsCompl_symm_apply_left]
  have hleft' (A : S) (x : F) : (transform A).symm (x, 0) = (x, 0) :=
    (transform A).symm_apply_eq.mpr (hleft A x).symm
  let f (A : S) : T →ₗ[ZMod 2] F :=
    (LinearMap.fst (ZMod 2) F T).comp ((transform A).toLinearMap.comp (LinearMap.inr (ZMod 2) F T))
  let g (E : (F × T) ≃ₗ[ZMod 2] (F × T)) : T →ₗ[ZMod 2] T :=
    (LinearMap.snd (ZMod 2) F T).comp (E.toLinearMap.comp (LinearMap.inr (ZMod 2) F T))
  have hsplit (E : (F × T) ≃ₗ[ZMod 2] (F × T)) (h : ∀ x : F, E (x, 0) = (x, 0))
      (x : F) (y : T) : (E (x, y)).2 = g E y := by
    have hxy : ((x, y) : F × T) = (x, 0) + (0, y) := by simp
    rw [hxy, map_add, h x]
    change 0 + (E (0, y)).2 = (E (0, y)).2
    exact zero_add _
  have hinv (A : S) : (g (transform A).symm).comp (g (transform A)) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    change g (transform A).symm ((transform A (0, y)).2) = y
    rw [← hsplit (transform A).symm (hleft' A), LinearEquiv.symm_apply_apply]
  have hinv' (A : S) : (g (transform A)).comp (g (transform A).symm) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    change g (transform A) (((transform A).symm (0, y)).2) = y
    rw [← hsplit (transform A) (hleft A), LinearEquiv.apply_symm_apply]
  let b (A : S) : T ≃ₗ[ZMod 2] T :=
    LinearEquiv.ofLinearMap (g (transform A)) (g (transform A).symm) (hinv' A) (hinv A)
  let encode (A : S) := (f A, b A)
  have henc : Function.Injective encode := by
    intro A B h
    have hfst : f A = f B := congrArg Prod.fst h
    have hsnd : b A = b B := congrArg Prod.snd h
    have hright (y : T) : transform A (0, y) = transform B (0, y) := Prod.ext
      (LinearMap.congr_fun hfst y) (LinearEquiv.congr_fun hsnd y)
    have htrans : transform A = transform B := by
      apply LinearEquiv.ext
      rintro ⟨x, y⟩
      have hxy : ((x, y) : F × T) = (x, 0) + (0, y) := by simp
      rw [hxy, map_add, map_add, hleft A x, hleft B x, hright y]
    apply Subtype.ext
    apply AddEquiv.ext
    intro v
    have h := LinearEquiv.congr_fun htrans (e.symm v)
    change e.symm (A.val (e (e.symm v))) = e.symm (B.val (e (e.symm v))) at h
    rw [e.apply_symm_apply] at h
    exact e.symm.injective h
  let : Finite (T →ₗ[ZMod 2] F) := Finite.of_injective (fun A : T →ₗ[ZMod 2] F => (A : T → F)) DFunLike.coe_injective
  let : Finite (T ≃ₗ[ZMod 2] T) := Finite.of_injective (fun A : T ≃ₗ[ZMod 2] T => (A : T → T)) DFunLike.coe_injective
  have hcard := Nat.card_le_card_of_injective encode henc
  change Nat.card S ≤ Nat.card ((T →ₗ[ZMod 2] F) × (T ≃ₗ[ZMod 2] T)) at hcard
  rw [Nat.card_prod, binaryLinearAut_card, ← Nat.card_congr ((Module.finBasis (ZMod 2) T).constr (ZMod 2)).toEquiv,
    Nat.card_fun, (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)), Nat.card_fin, Nat.card_zmod, ← pow_mul] at hcard
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq F T
  rw [hT.sup_eq_top, hT.disjoint.eq_bot, finrank_bot, add_zero, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have ht : Module.finrank (ZMod 2) T = d - Module.finrank (ZMod 2) F := by omega
  rwa [ht] at hcard

/-- Count automorphisms with fixed-space dimension `f` by their fixed spaces. -/
theorem card_fixedSubspace_finrank_eq_le (d f : ℕ) :
    Nat.card {A : AddAut (Fin d → ZMod 2) //
      Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker = f} ≤
      gaussCard d f * (2 ^ (f * (d - f)) * glCard (d - f)) := by
  classical
  let V := Fin d → ZMod 2
  let fix (A : AddAut V) := (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
  let S := {A : AddAut V // Module.finrank (ZMod 2) (fix A) = f}
  let X := DimSubspace V f
  let B (F : X) := {A : AddAut V // ∀ x : F.val, A x = x.val}
  let encode (A : S) : Σ F, B F :=
    ⟨⟨fix A.val, A.property⟩, ⟨A.val, fun x => sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)⟩⟩
  have henc : Function.Injective encode := fun _ _ h => Subtype.ext <|
    congrArg (fun z : Σ F, B F => z.2.val) h
  let : Finite (AddAut V) := finite_addAut d
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun F : Submodule (ZMod 2) V => (F : Set V)) SetLike.coe_injective
  let : Fintype X := Fintype.ofFinite X
  let : ∀ F, Finite (B F) := fun F => by
    dsimp only [B]
    infer_instance
  have hB (F : X) : Nat.card (B F) ≤ 2 ^ (f * (d - f)) * glCard (d - f) := by
    have h := card_pointwise_fixedSubspace_le F.val
    dsimp only at h
    rwa [F.property] at h
  calc
    Nat.card S ≤ Nat.card (Σ F, B F) := Nat.card_le_card_of_injective encode henc
    _ = ∑ F : X, Nat.card (B F) := Nat.card_sigma
    _ ≤ ∑ _ : X, (2 ^ (f * (d - f)) * glCard (d - f)) := Finset.sum_le_sum fun F _ => hB F
    _ = _ := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card]
      rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_pointwise_fixedSubspace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_pointwise_fixedSubspace_le

/-- info: 'Erdos1160.Higman.card_fixedSubspace_finrank_eq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_fixedSubspace_finrank_eq_le
