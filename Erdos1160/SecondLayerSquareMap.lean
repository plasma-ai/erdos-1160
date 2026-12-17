module

public import Erdos1160.SecondLayerPolarization

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The images of the ambient squares span the second exponent-two layer modulo the third. -/
theorem span_secondLayer_of_square_lifts {G : Type*} [Group G] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let v (x : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : ExponentTwoLayerSpace R := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (q : ExponentTwoLayerSpace (⊤ : Subgroup G) → ExponentTwoLayerSpace R),
      (∀ x : G, q (v x) = w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩) →
      Submodule.span (ZMod 2) (Set.range q) = ⊤ := by
  dsimp only
  intro q hq
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let Q := QuotientGroup.mk' (K.subgroupOf R)
  let T := Submodule.span (ZMod 2) (Set.range q)
  let S : Subgroup R := T.toAddSubgroup.toSubgroup.comap Q
  let N := S.map R.subtype
  have hNR : N ≤ R := map_subtype_le S
  have hKN : K ≤ N := by
    intro g hg
    let r : R := ⟨g, exponentTwoLayer_le R hg⟩
    refine ⟨r, ?_, rfl⟩
    change Additive.ofMul (Q r) ∈ T
    have hr : Q r = 1 := (QuotientGroup.eq_one_iff r).mpr hg
    rw [hr]
    exact T.zero_mem
  let : N.Normal := exponentTwoIntermediate_normal R ⟨N, hKN, hNR⟩
  let f := QuotientGroup.mk' N
  have hsq (x : G) : f x ^ 2 = 1 := by
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩, ?_, rfl⟩
    change Additive.ofMul (Q ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩) ∈ T
    rw [← hq x]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hInv (x : G) : (f x)⁻¹ = f x :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq x)
  have hcomm (x y : G) : Commute (f x) (f y) := by
    have hxy : (f x * f y) ^ 2 = 1 := by rw [← map_mul, hsq]
    calc
      f x * f y = (f x * f y)⁻¹ :=
        (inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hxy)).symm
      _ = f y * f x := by rw [mul_inv_rev, hInv, hInv]
  have hRN : R ≤ N := by
    have h := exponentTwoLayer_top_le_ker f hcomm hsq
    rwa [QuotientGroup.ker_mk'] at h
  apply top_unique
  intro a _
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) a.toMul
  obtain ⟨y, hy, hxy⟩ := hRN x.property
  have he : y = x := Subtype.ext hxy
  subst y
  change Additive.ofMul (Q x) ∈ T at hy
  rwa [hx, ofMul_toMul] at hy

/-- The square of a lift defines a map on the first exponent-two quotient. Its
polarization is the ambient commutator modulo the third layer, and its values
span the second quotient. -/
theorem exists_secondLayer_square_polarization (G : Type*) [Group G] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∃ (q : V → W) (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W),
      (∀ x : G, q (v x) = w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩) ∧
      (∀ x y : G, β (v x) (v y) = w ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩) ∧
      (∀ x : V, β x x = 0) ∧
      (∀ x y : V, q (x + y) = q x + q y + β x y) ∧
      Submodule.span (ZMod 2) (Set.range q) = ⊤ := by
  dsimp only
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let Q := QuotientGroup.mk' K
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  let v (x : G) : V := Additive.ofMul (qV ⟨x, mem_top x⟩)
  let sq (x : G) : R := ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  let s (x : G) : W := Additive.ofMul (qW (sq x))
  let f := Q.comp R.subtype
  have hker : K.subgroupOf R = f.ker := by
    ext x
    change (x : G) ∈ K ↔ Q x = 1
    exact (QuotientGroup.eq_one_iff _).symm
  let e := QuotientGroup.lift (K.subgroupOf R) f hker.le
  have he : Function.Injective e := (QuotientGroup.injective_lift_iff _ f hker.le).mpr hker
  have hes (x : G) : e (s x).toMul = Q x ^ 2 := map_pow Q x 2
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) x.toMul
    refine ⟨y, ?_⟩
    change Additive.ofMul (qV y) = x
    rw [hy, ofMul_toMul]
  have hvMul (x y : G) : v (x * y) = v x + v y := by
    change Additive.ofMul (qV (⟨x, mem_top x⟩ * ⟨y, mem_top y⟩)) =
      Additive.ofMul (qV ⟨x, mem_top x⟩ * qV ⟨y, mem_top y⟩)
    rw [map_mul]
  have hcentral (x : G) (hx : x ∈ R) :
      Q x ∈ center (G ⧸ K) := exponentTwoLayer_quotient_central R (mem_map_of_mem Q hx)
  have hsquare (x : G) (hx : x ∈ R) :
      Q x ^ 2 = 1 := exponentTwoLayer_quotient_square R (mem_map_of_mem Q hx)
  have hs : s.FactorsThrough v := by
    intro x y h
    have hxy : qV (⟨x, mem_top x⟩ : (⊤ : Subgroup G)) = qV ⟨y, mem_top y⟩ :=
      Additive.ofMul.injective h
    obtain ⟨z, hz, hxyz⟩ := (QuotientGroup.mk'_eq_mk' _).mp hxy
    have hzR : (z : G) ∈ R := hz
    have hy : x * (z : G) = y := congrArg Subtype.val hxyz
    apply Additive.toMul.injective
    apply he
    rw [hes, hes, ← hy, map_mul]
    have hc : Commute (Q x) (Q z) := mem_center_iff.mp (hcentral z hzR) (Q x)
    rw [hc.mul_pow, hsquare z hzR, mul_one]
  let q := Function.extend v s 0
  have hq (x : G) : q (v x) = s x := hs.extend_apply 0 x
  obtain ⟨β, hβdiag, hβ⟩ := exists_secondLayer_polarization G
  refine ⟨q, β, hq, hβ, hβdiag, ?_, span_secondLayer_of_square_lifts q hq⟩
  intro u t
  obtain ⟨x, rfl⟩ := hv u
  obtain ⟨y, rfl⟩ := hv t
  rw [← hvMul, hq, hq, hq, hβ]
  apply Additive.toMul.injective
  apply he
  change e (s (x * y)).toMul =
    e ((s x).toMul * (s y).toMul * qW ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩)
  rw [map_mul, map_mul, hes, hes, hes, show
    e (qW ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩) = Q ⁅x, y⁆ from rfl,
    map_mul, map_commutatorElement]
  let C := ⁅Q x, Q y⁆
  have hc : C ∈ center (G ⧸ K) := by
    rw [show C = Q ⁅x, y⁆ from (map_commutatorElement Q x y).symm]
    exact hcentral _ (ambient_commutator_mem_second x y)
  have hxs : Q x ^ 2 ∈ center (G ⧸ K) := by
    rw [← map_pow]
    exact hcentral _ (square_mem_exponentTwoLayer (mem_top x))
  have hswap : C * (Q y * Q x) = Q x * Q y := by
    simp [C, commutatorElement_def, mul_assoc]
  calc
    (Q x * Q y) ^ 2 = (C * (Q y * Q x)) * (Q x * Q y) := by rw [hswap, pow_two]
    _ = C * ((Q y * Q x ^ 2) * Q y) := by simp only [pow_two, mul_assoc]
    _ = C * (Q x ^ 2 * Q y ^ 2) := by
      rw [mem_center_iff.mp hxs (Q y), mul_assoc, ← pow_two]
    _ = Q x ^ 2 * Q y ^ 2 * C := (mem_center_iff.mp hc _).symm

end Erdos1160

/-- info: 'Erdos1160.span_secondLayer_of_square_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.span_secondLayer_of_square_lifts

/-- info: 'Erdos1160.exists_secondLayer_square_polarization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_secondLayer_square_polarization
