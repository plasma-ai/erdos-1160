module

public import Erdos1160.ExponentTwoLayerChildren
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem binary_multiplicative_sq {B : Type*} [AddCommGroup B] [Module (ZMod 2) B]
    (b : Multiplicative B) : b ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change 2 • b.toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]

/-- A subgroup with binary coordinates has exponent dividing two. -/
theorem square_eq_one_of_binaryCoordinates {G B : Type*} [Group G] [AddCommGroup B]
    [Module (ZMod 2) B] {K : Subgroup G} (e : K ≃* Multiplicative B) (x : G) (hx : x ∈ K) :
    x ^ 2 = 1 := by
  let x' : K := ⟨x, hx⟩
  have h : x' ^ 2 = 1 := e.injective (by rw [map_pow, map_one, binary_multiplicative_sq])
  exact congrArg Subtype.val h

/-- In binary coordinates for a central elementary third layer, the
commutator descends to a vector-valued bilinear pairing of the preceding layers. -/
theorem exists_elementaryThirdLayer_commutator_pairing {G B : Type*} [Group G] [AddCommGroup B]
    [Module (ZMod 2) B]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    ∀ e : K ≃* Multiplicative B,
      ∃ c : ExponentTwoLayerSpace R →ₗ[ZMod 2] ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] B,
        ∀ (x : R) (y : G),
          ((e.symm (Multiplicative.ofAdd (c
            (Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x))
            (Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩))))) : G) =
          ⁅(x : G), y⁆ := by
  intro R K e
  let V := ExponentTwoLayerQuotient (⊤ : Subgroup G)
  let W := ExponentTwoLayerQuotient R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  have hR : ⁅R, ⊤⁆ ≤ K := le_sup_left
  let f (x : R) : G →* Multiplicative B := e.toMonoidHom.comp
    ((centralCommutatorRight hcent hR x).codRestrict K
      (fun y => hR (commutator_mem_commutator x.property (mem_top y))))
  have hker (x : R) : R ≤ (f x).ker := exponentTwoLayer_top_le_ker (f x)
    (fun y z => Commute.all (f x y) (f x z))
    (fun y => binary_multiplicative_sq (f x y))
  let r (x : R) : V →* Multiplicative B := QuotientGroup.lift (R.subgroupOf (⊤ : Subgroup G))
    ((f x).comp (⊤ : Subgroup G).subtype) (fun _ hy => hker x hy)
  have hr (x : R) (y : (⊤ : Subgroup G)) : r x (qV y) = f x y := rfl
  let t : R →* (V →* Multiplicative B) :=
    { toFun := r
      map_one' := by
        apply MonoidHom.ext
        intro y
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
        change r (1 : R) (qV y) = 1
        rw [hr]
        have h : ⁅((1 : R) : G), (y : G)⁆ = 1 := commutatorElement_one_left _
        change e ⟨_, _⟩ = 1
        rw [← map_one e]
        exact congrArg e (Subtype.ext h)
      map_mul' := by
        intro x z
        apply MonoidHom.ext
        intro y
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
        change r (x * z) (qV y) = r x (qV y) * r z (qV y)
        rw [hr, hr, hr]
        have h := (centralCommutatorLeft hcent hR (y : G)).map_mul x z
        change e ⟨_, _⟩ = e ⟨_, _⟩ * e ⟨_, _⟩
        rw [← map_mul e]
        exact congrArg e (Subtype.ext h) }
  have ht : K.subgroupOf R ≤ t.ker := by
    intro x hx
    change t x = 1
    apply MonoidHom.ext
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
    change r x (qV y) = 1
    rw [hr]
    have h : ⁅(x : G), (y : G)⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      ((mem_center_iff.mp (hcent hx) (y : G)).symm)
    change e ⟨_, _⟩ = 1
    rw [← map_one e]
    exact congrArg e (Subtype.ext h)
  let m : W →* (V →* Multiplicative B) := QuotientGroup.lift (K.subgroupOf R) t ht
  let a (x : W) : ExponentTwoLayerSpace (⊤ : Subgroup G) →+ B :=
    { toFun := fun y => (m x y.toMul).toAdd
      map_zero' := by
        change (m x 1).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro y z
        change (m x (y.toMul * z.toMul)).toAdd = (m x y.toMul).toAdd + (m x z.toMul).toAdd
        rw [map_mul]
        rfl }
  let b : ExponentTwoLayerSpace R →+ (ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] B) :=
    { toFun := fun x => (a x.toMul).toZModLinearMap 2
      map_zero' := by
        apply LinearMap.ext
        intro y
        change (m 1 y.toMul).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        change (m (x.toMul * z.toMul) y.toMul).toAdd =
          (m x.toMul y.toMul).toAdd + (m z.toMul y.toMul).toAdd
        rw [map_mul]
        rfl }
  refine ⟨b.toZModLinearMap 2, ?_⟩
  intro x y
  have hm : m (qW x) = r x := rfl
  change ((e.symm (m (qW x) (qV ⟨y, mem_top y⟩))) : G) = _
  rw [hm, hr]
  change ((e.symm (e ⟨_, _⟩)) : G) = _
  rw [e.symm_apply_apply]
  rfl


/-- A chosen output coordinate of the vector commutator is a scalar
bilinear pairing. The vector still represents the full group commutator. -/
theorem exists_elementaryThirdLayer_coordinate_pairing {G : Type*} [Group G] {m : ℕ} (i : Fin m)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (y : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
    let qW (x : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x)
    ∀ e : K ≃* Multiplicative (Fin m → ZMod 2),
      ∃ (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin m → ZMod 2)) (p : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
        (∀ a b, p a b = c a b i) ∧
        ∀ (x : R) (y : G),
          ((e.symm (Multiplicative.ofAdd (c (qW x) (qV y)))) : G) = ⁅(x : G), y⁆ := by
  dsimp only
  intro e
  obtain ⟨c, hc⟩ := exists_elementaryThirdLayer_commutator_pairing hcent e
  exact ⟨c, c.compr₂ (LinearMap.proj i), fun _ _ => rfl, hc⟩

end Erdos1160

/-- info: 'Erdos1160.exists_elementaryThirdLayer_commutator_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_elementaryThirdLayer_commutator_pairing

/-- info: 'Erdos1160.exists_elementaryThirdLayer_coordinate_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_elementaryThirdLayer_coordinate_pairing
