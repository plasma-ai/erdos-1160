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

/-- Lift bases for the first two elementary quotients and choose a generator
of the third layer. Their ordered binary words give coordinates in the
second layer and in the full group. -/
theorem exists_thirdLayer_normalized_coordinates {G : Type*} [Group G] {d k : ℕ}
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (e : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (ZMod 2)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let hKR : K ≤ R := exponentTwoLayer_le R
    ∃ (x : Fin d → G) (y : Fin k → R) (z : K),
      (∀ i, v (Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x i, mem_top _⟩)) =
        Pi.single i 1) ∧
      (∀ j, w (Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) (y j))) = Pi.single j 1) ∧
      e z = Multiplicative.ofAdd 1 ∧
      Function.Bijective (fun p : (Fin k → ZMod 2) × ZMod 2 =>
        bitWord y p.1 * (Subgroup.inclusion hKR z) ^ p.2.val) ∧
      Function.Bijective (fun p : (Fin d → ZMod 2) × (Fin k → ZMod 2) × ZMod 2 =>
        ((bitWord y p.2.1 * (Subgroup.inclusion hKR z) ^ p.2.2.val : R) : G) * bitWord x p.1) ∧
      ∀ L : Subgroup G, (∀ i, x i ∈ L) → (∀ j, (y j : G) ∈ L) → (z : G) ∈ L → L = ⊤ := by
  dsimp only
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hKR : K ≤ R := exponentTwoLayer_le R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  let πV : G →* Multiplicative (Fin d → ZMod 2) :=
    v.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp
      (qV.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom)
  let πW : R →* Multiplicative (Fin k → ZMod 2) := w.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp qW
  have hπV (g : G) : πV g = Multiplicative.ofAdd (v (Additive.ofMul (qV ⟨g, mem_top g⟩))) := rfl
  have hπW (r : R) : πW r = Multiplicative.ofAdd (w (Additive.ofMul (qW r))) := rfl
  have hVker (g : G) : πV g = 1 ↔ g ∈ R := by
    rw [hπV]
    change v (Additive.ofMul (qV ⟨g, mem_top g⟩)) = 0 ↔ g ∈ R
    rw [← map_zero v, v.injective.eq_iff]
    change (⟨g, mem_top g⟩ : (⊤ : Subgroup G)) ∈ qV.ker ↔ g ∈ R
    rw [show qV.ker = R.subgroupOf ⊤ from QuotientGroup.ker_mk' _]
    rfl
  have hWker (r : R) : πW r = 1 ↔ (r : G) ∈ K := by
    rw [hπW]
    change w (Additive.ofMul (qW r)) = 0 ↔ (r : G) ∈ K
    rw [← map_zero w, w.injective.eq_iff]
    change r ∈ qW.ker ↔ (r : G) ∈ K
    rw [show qW.ker = K.subgroupOf R from QuotientGroup.ker_mk' _]
    rfl
  choose x' hx' using fun i : Fin d => QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G))
    (v.symm (Pi.single i 1)).toMul
  choose y hy using fun j : Fin k => QuotientGroup.mk'_surjective (K.subgroupOf R)
    (w.symm (Pi.single j 1)).toMul
  let x (i : Fin d) : G := x' i
  let I : K →* R := Subgroup.inclusion hKR
  let z : K := e.symm (Multiplicative.ofAdd 1)
  have hz : e z = Multiplicative.ofAdd 1 := e.apply_symm_apply _
  have hxv (i : Fin d) : v (Additive.ofMul (qV ⟨x i, mem_top _⟩)) = Pi.single i 1 := by
    change v (Additive.ofMul (qV (x' i))) = _
    rw [hx', ofMul_toMul, LinearEquiv.apply_symm_apply]
  have hyw (j : Fin k) : w (Additive.ofMul (qW (y j))) = Pi.single j 1 := by
    rw [hy, ofMul_toMul, LinearEquiv.apply_symm_apply]
  have hx (i : Fin d) : πV (x i) = Multiplicative.ofAdd (Pi.single i 1) := by rw [hπV, hxv]
  have hy' (j : Fin k) : πW (y j) = Multiplicative.ofAdd (Pi.single j 1) := by rw [hπW, hyw]
  have hxword := map_bitWord_coordinates πV x hx
  have hyword := map_bitWord_coordinates πW y hy'
  let t (a : ZMod 2) : R := I z ^ a.val
  have ht (a : ZMod 2) : t a = I (e.symm (Multiplicative.ofAdd a)) := by
    rcases zmod_two_cases a with rfl | rfl
    · change I z ^ (0 : ZMod 2).val = I (e.symm 1)
      rw [map_one, map_one, ZMod.val_zero, pow_zero]
    · change I z ^ (1 : ZMod 2).val = I z
      simp [ZMod.val_one_eq_one_mod]
  have hπt (a : ZMod 2) : πW (t a) = 1 := by
    rw [hWker, ht]
    exact (e.symm (Multiplicative.ofAdd a)).property
  have hti : Function.Injective t := by
    intro a b h
    rw [ht, ht] at h
    have h' : (e.symm (Multiplicative.ofAdd a) : G) = (e.symm (Multiplicative.ofAdd b) : G) :=
      congrArg (fun r : R => (r : G)) h
    exact Multiplicative.ofAdd.injective (e.symm.injective (Subtype.ext h'))
  let c (p : (Fin k → ZMod 2) × ZMod 2) : R := bitWord y p.1 * t p.2
  have hc : Function.Bijective c := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      change bitWord y a * t b = bitWord y a' * t b' at h
      have hh := congrArg πW h
      rw [map_mul, map_mul, hyword, hyword, hπt, hπt, mul_one, mul_one] at hh
      have ha := Multiplicative.ofAdd.injective hh
      subst a'
      exact Prod.ext rfl (hti (mul_left_cancel h))
    · intro r
      let a := (πW r).toAdd
      let u := (bitWord y a)⁻¹ * r
      have hu : (u : G) ∈ K := hWker u |>.mp (by
        change πW ((bitWord y a)⁻¹ * r) = 1
        rw [map_mul, map_inv, hyword, show Multiplicative.ofAdd a = πW r from rfl, inv_mul_cancel])
      let u' : K := ⟨u, hu⟩
      refine ⟨(a, (e u').toAdd), ?_⟩
      change bitWord y a * t (e u').toAdd = r
      rw [ht, show Multiplicative.ofAdd (e u').toAdd = e u' from rfl, e.symm_apply_apply]
      change bitWord y a * ((bitWord y a)⁻¹ * r) = r
      exact mul_inv_cancel_left _ _
  let C (p : (Fin d → ZMod 2) × (Fin k → ZMod 2) × ZMod 2) : G := (c p.2 : G) * bitWord x p.1
  have hC : Function.Bijective C := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      change (c b : G) * bitWord x a = (c b' : G) * bitWord x a' at h
      have hh := congrArg πV h
      rw [map_mul, map_mul, hxword, hxword, (hVker _).mpr (c b).property,
        (hVker _).mpr (c b').property, one_mul, one_mul] at hh
      have ha := Multiplicative.ofAdd.injective hh
      subst a'
      exact Prod.ext rfl (hc.1 (Subtype.ext (mul_right_cancel h)))
    · intro g
      let a := (πV g).toAdd
      let u := g * (bitWord x a)⁻¹
      have hu : u ∈ R := hVker u |>.mp (by
        change πV (g * (bitWord x a)⁻¹) = 1
        rw [map_mul, map_inv, hxword, show Multiplicative.ofAdd a = πV g from rfl, mul_inv_cancel])
      obtain ⟨b, hb⟩ := hc.2 ⟨u, hu⟩
      refine ⟨(a, b), ?_⟩
      change (c b : G) * bitWord x a = g
      rw [hb]
      change (g * (bitWord x a)⁻¹) * bitWord x a = g
      exact inv_mul_cancel_right _ _
  refine ⟨x, y, z, hxv, hyw, hz, hc, hC, ?_⟩
  intro L hLx hLy hLz
  apply top_unique
  intro g _
  obtain ⟨p, rfl⟩ := hC.2 g
  have hLyword := bitWord_mem_of_images_mem R.subtype L y hLy p.2.1
  have hLxword := bitWord_mem_of_images_mem (MonoidHom.id G) L x hLx p.1
  exact L.mul_mem (L.mul_mem hLyword (L.pow_mem hLz p.2.2.val)) hLxword

end Erdos1160

/-- info: 'Erdos1160.exists_thirdLayer_normalized_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_thirdLayer_normalized_coordinates
