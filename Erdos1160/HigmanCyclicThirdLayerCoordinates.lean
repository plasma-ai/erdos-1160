module

public import Erdos1160.ThirdLayerCommutatorPairing
public import Erdos1160.HigmanWord

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

open Higman

private theorem bitWord_mem_of_images_mem {G H : Type*} [Group G] [Group H] (f : H →* G)
    (L : Subgroup G) {d : ℕ} (a : Fin d → H) (ha : ∀ i, f (a i) ∈ L) (v : Fin d → ZMod 2) :
    f (bitWord a v) ∈ L := by
  induction d with
  | zero => rw [bitWord, map_one]; exact L.one_mem
  | succ d ih =>
    rw [bitWord, map_mul, map_pow]
    exact L.mul_mem (ih _ (fun j => ha j.succ) _) (L.pow_mem (ha 0) _)

/-- Natural powers of the chosen generator give the cyclic coordinates. -/
theorem cyclic_coordinate_pow {K : Type*} [Group K] {m : ℕ} [NeZero m]
    (e : K ≃* Multiplicative (ZMod m)) (a : ZMod m) :
    (e.symm (Multiplicative.ofAdd 1)) ^ a.val = e.symm (Multiplicative.ofAdd a) := by
  apply e.injective
  rw [map_pow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  change Multiplicative.ofAdd (a.val • (1 : ZMod m)) = Multiplicative.ofAdd a
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Lifts of the two binary bases and a cyclic third-layer generator
provide all second-layer words and generate the ambient group. -/
theorem exists_thirdLayer_cyclic_word_coordinates {G : Type*} [Group G] {d k m : ℕ} [NeZero m]
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (e : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (ZMod m)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let hKR : K ≤ R := exponentTwoLayer_le R
    ∃ (x : Fin d → G) (y : Fin k → R) (z : K),
      (∀ i, v (Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x i, mem_top _⟩)) =
        Pi.single i 1) ∧
      (∀ j, w (Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) (y j))) = Pi.single j 1) ∧
      e z = Multiplicative.ofAdd 1 ∧
      Function.Surjective (fun p : (Fin k → ZMod 2) × ZMod m =>
        bitWord y p.1 * (Subgroup.inclusion hKR z) ^ p.2.val) ∧
      ∀ L : Subgroup G, (∀ i, x i ∈ L) → (∀ j, (y j : G) ∈ L) → (z : G) ∈ L → L = ⊤ := by
  dsimp only
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let I : K →* R := inclusion (exponentTwoLayer_le R)
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  let πV : G →* Multiplicative (Fin d → ZMod 2) :=
    v.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp
      (qV.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom)
  let πW : R →* Multiplicative (Fin k → ZMod 2) := w.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp qW
  choose a ha using fun i : Fin d => QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G))
    (v.symm (Pi.single i 1)).toMul
  choose y hy using fun j : Fin k => QuotientGroup.mk'_surjective (K.subgroupOf R)
    (w.symm (Pi.single j 1)).toMul
  let x (i : Fin d) : G := a i
  let z := e.symm (Multiplicative.ofAdd 1)
  have hx (i : Fin d) : v (Additive.ofMul (qV ⟨x i, mem_top _⟩)) = Pi.single i 1 := by
    change v (Additive.ofMul (qV (a i))) = _
    rw [ha, ofMul_toMul, LinearEquiv.apply_symm_apply]
  have hy' (j : Fin k) : w (Additive.ofMul (qW (y j))) = Pi.single j 1 := by
    rw [hy, ofMul_toMul, LinearEquiv.apply_symm_apply]
  have hxword := map_bitWord_coordinates πV x (fun i => congrArg Multiplicative.ofAdd (hx i))
  have hyword := map_bitWord_coordinates πW y (fun j => congrArg Multiplicative.ofAdd (hy' j))
  have hWker (r : R) : πW r = 1 ↔ (r : G) ∈ K := by
    change w (Additive.ofMul (qW r)) = 0 ↔ (r : G) ∈ K
    rw [← map_zero w, w.injective.eq_iff]
    change r ∈ qW.ker ↔ (r : G) ∈ K
    rw [QuotientGroup.ker_mk']
    rfl
  have hVker (g : G) : πV g = 1 ↔ g ∈ R := by
    change v (Additive.ofMul (qV ⟨g, mem_top g⟩)) = 0 ↔ g ∈ R
    rw [← map_zero v, v.injective.eq_iff]
    change (⟨g, mem_top g⟩ : (⊤ : Subgroup G)) ∈ qV.ker ↔ g ∈ R
    rw [QuotientGroup.ker_mk']
    rfl
  let T (p : (Fin k → ZMod 2) × ZMod m) : R := bitWord y p.1 * (I z) ^ p.2.val
  have hT : Function.Surjective T := by
    as_aux_lemma =>
      intro r
      let b := (πW r).toAdd
      let u := (bitWord y b)⁻¹ * r
      have hu : (u : G) ∈ K := (hWker u).mp (by
        change πW ((bitWord y b)⁻¹ * r) = 1
        rw [map_mul, map_inv, hyword, show Multiplicative.ofAdd b = πW r from rfl, inv_mul_cancel])
      let uK : K := ⟨u, hu⟩
      refine ⟨(b, (e uK).toAdd), ?_⟩
      change bitWord y b * (I z) ^ (e uK).toAdd.val = r
      rw [← map_pow I, cyclic_coordinate_pow e, show Multiplicative.ofAdd (e uK).toAdd = e uK from rfl,
        e.symm_apply_apply]
      change bitWord y b * ((bitWord y b)⁻¹ * r) = r
      exact mul_inv_cancel_left _ _
  refine ⟨x, y, z, hx, hy', e.apply_symm_apply _, hT, ?_⟩
  intro L hLx hLy hLz
  apply top_unique
  intro g _
  let b := (πV g).toAdd
  let u := g * (bitWord x b)⁻¹
  have hu : u ∈ R := (hVker u).mp (by
    change πV (g * (bitWord x b)⁻¹) = 1
    rw [map_mul, map_inv, hxword, show Multiplicative.ofAdd b = πV g from rfl, mul_inv_cancel])
  obtain ⟨p, hp⟩ := hT ⟨u, hu⟩
  have hLlower : (T p : G) ∈ L := by
    change R.subtype (bitWord y p.1 * (I z) ^ p.2.val) ∈ L
    rw [map_mul, map_pow]
    exact L.mul_mem (bitWord_mem_of_images_mem R.subtype L y hLy _) (L.pow_mem hLz _)
  have hLxu := bitWord_mem_of_images_mem (MonoidHom.id G) L x hLx b
  rw [hp] at hLlower
  have hLmul : (g * (bitWord x b)⁻¹) * bitWord x b ∈ L := L.mul_mem hLlower hLxu
  rwa [inv_mul_cancel_right] at hLmul

end Erdos1160

/-- info: 'Erdos1160.exists_thirdLayer_cyclic_word_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_thirdLayer_cyclic_word_coordinates
