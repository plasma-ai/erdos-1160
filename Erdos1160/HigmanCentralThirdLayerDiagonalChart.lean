module

public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanJacobiRank
public import Erdos1160.ThirdLayerBasisCoordinates
public import Erdos1160.ElementaryThirdLayerRelations

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

private theorem map_ordered_word {G H : Type*} [Group G] [Group H] (f : G →* H) {d : ℕ}
    (a : Fin d → G) (v : Fin d → ZMod 2) : f (bitWord a v) = bitWord (f ∘ a) v := by
  induction d with
  | zero => exact map_one f
  | succ d ih => rw [bitWord, bitWord, map_mul, map_pow, ih]; rfl

private theorem central_word_val {G : Type*} [Group G] {R K : Subgroup G} {k t : ℕ}
    (h : K ≤ R) (y : Fin k → R) (z : Fin t → K) (p : CentralThirdLayerCoordinate k t) :
    ((bitWord y p.1 * bitWord (Subgroup.inclusion h ∘ z) p.2 : R) : G) =
      centralThirdLayerWord (fun j => (z j : G)) (fun j => (y j : G)) p :=
  (R.subtype.map_mul _ _).trans (congrArg₂ (· * ·)
    (map_ordered_word R.subtype y p.1)
    (map_ordered_word R.subtype (Subgroup.inclusion h ∘ z) p.2))

private theorem central_word_projection {G : Type*} [Group G] {R K : Subgroup G} {k t : ℕ}
    (h : K ≤ R) (π : R →* Multiplicative (Fin k → ZMod 2)) (y : Fin k → R) (z : Fin t → K)
    (hy : ∀ j, π (y j) = Multiplicative.ofAdd (Pi.single j 1))
    (hz : ∀ j, π (Subgroup.inclusion h (z j)) = 1) (p : CentralThirdLayerCoordinate k t) :
    π (bitWord y p.1 * bitWord (Subgroup.inclusion h ∘ z) p.2) = Multiplicative.ofAdd p.1 := by
  have hzword : π (bitWord (Subgroup.inclusion h ∘ z) p.2) = 1 := by
    rw [map_bitWord]
    simp [hz]
  rw [map_mul, hzword, mul_one, map_bitWord_coordinates π y hy]

set_option maxHeartbeats 800000 in
/-- A central third-layer chart carries the full action, the vector-valued
Jacobi relations, and actual commutator lifts for the strict coefficients. -/
theorem exists_centralThirdLayerChart_with_strict_basis_coefficients_of_coordinates
    {G : Type*} [Group G] {d k t : ℕ}
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin t → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin t → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      ∃ (C : CentralThirdLayerRelatorData d k t) (x : Fin d → G),
        (∀ i j, C.action i j = c (w.symm (Pi.single j 1)) (v.symm (Pi.single i 1))) ∧
        (∀ i, qV (x i) = v.symm (Pi.single i 1)) ∧
        (∀ p : Idx d, p.val.1 < p.val.2 →
          (C.coeff p).1 = w (qW ⟨⁅x p.val.1, x p.val.2⁆, commutator_mem_second_exponentTwoLayer _ _⟩)) ∧
        (∀ q : JacobiTriple d,
          c (w.symm (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1)
            (v.symm (Pi.single q.val.1 1)) +
          c (w.symm (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1)
            (v.symm (Pi.single q.val.2.1 1)) +
          c (w.symm (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1)
            (v.symm (Pi.single q.val.2.2 1)) = 0) ∧
        Nonempty (CentralThirdLayerChart C G) := by
  dsimp only
  intro e c hc
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let I : K →* R := inclusion (exponentTwoLayer_le R)
  let qV (g : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
  let q := QuotientGroup.mk' (K.subgroupOf R)
  let qW (a : R) : ExponentTwoLayerSpace R := Additive.ofMul (q a)
  have hsq (a : G) (ha : a ∈ K) : a ^ 2 = 1 := square_eq_one_of_binaryCoordinates e a ha
  let E : Multiplicative (Fin t → ZMod 2) →* G := K.subtype.comp e.symm.toMonoidHom
  let φ (u : Fin t → ZMod 2) := E (Multiplicative.ofAdd u)
  have hφ (a : R) (g : G) : φ (c (qW a) (qV g)) = ⁅(a : G), g⁆ := hc a g
  obtain ⟨x, y, z, hx, hy, hz, hword, _, hgen⟩ :=
    exists_thirdLayer_normalized_basis_coordinates v w e
  let Z (j : Fin t) : G := z j
  let Y (j : Fin k) : G := y j
  let T (p : CentralThirdLayerCoordinate k t) : R :=
    bitWord y p.1 * bitWord (I ∘ z) p.2
  let hT : Function.Surjective T := hword.surjective
  let code := Function.surjInv hT
  have hcode (a : R) : T (code a) = a := Function.surjInv_eq hT a
  have hword_val (p : CentralThirdLayerCoordinate k t) : (T p : G) = centralThirdLayerWord Z Y p :=
    central_word_val (exponentTwoLayer_le R) y z p
  have hcodeG (a : R) : centralThirdLayerWord Z Y (code a) = a :=
    (hword_val (code a)).symm.trans (congrArg (fun a : R => (a : G)) (hcode a))
  have hZword (u : Fin t → ZMod 2) : bitWord Z u = φ u := by
    as_aux_lemma =>
      have he : e (bitWord z u) = Multiplicative.ofAdd u :=
        map_bitWord_coordinates e.toMonoidHom z hz u
      calc
        bitWord Z u = K.subtype (bitWord z u) := (map_ordered_word K.subtype z u).symm
        _ = φ u := congrArg K.subtype (e.injective (he.trans (e.apply_symm_apply _).symm))
  let π : R →* Multiplicative (Fin k → ZMod 2) := w.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp q
  have hπ (a : R) : π a = Multiplicative.ofAdd (w (qW a)) := rfl
  have hπy (j : Fin k) : π (y j) = Multiplicative.ofAdd (Pi.single j 1) := by rw [hπ, hy j]
  have hπz (j : Fin t) : π (I (z j)) = 1 := by
    as_aux_lemma =>
      have hz' : I (z j) ∈ q.ker := by
        rw [show q.ker = K.subgroupOf R from QuotientGroup.ker_mk' _]
        exact (z j).property
      change w.toLinearMap.toAddMonoidHom.toMultiplicativeRight (q (I (z j))) = 1
      rw [show q (I (z j)) = 1 from hz', map_one]
  have hπT (p : CentralThirdLayerCoordinate k t) : π (T p) = Multiplicative.ofAdd p.1 :=
    central_word_projection (exponentTwoLayer_le R) π y z hπy hπz p
  have hcode_fst (a : R) : (code a).1 = w (qW a) :=
    Multiplicative.ofAdd.injective ((hπT (code a)).symm.trans ((congrArg π (hcode a)).trans (hπ a)))
  let B (a b : G) : R := ⟨⁅a, b⁆, mem_sup_left (commutator_mem_commutator (mem_top a) (mem_top b))⟩
  let S (a : G) : R := ⟨a ^ 2, square_mem_exponentTwoLayer (mem_top a)⟩
  let U (j : Fin k) : K := ⟨(Y j) ^ 2, square_mem_exponentTwoLayer (y j).property⟩
  let C : CentralThirdLayerRelatorData d k t :=
    { coeff := fun p => if p.val.1 = p.val.2 then code (S (x p.val.1))
        else code (B (x p.val.1) (x p.val.2))
      lowerSquare := fun j => (e (U j)).toAdd
      action := fun i j => c (qW (y j)) (qV (x i)) }
  have hV (i : Fin d) : qV (x i) = v.symm (Pi.single i 1) := by
    apply v.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hx i
  have hW (j : Fin k) : qW (y j) = w.symm (Pi.single j 1) := by
    apply w.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hy j
  have hcoeff (p : Idx d) (hp : p.val.1 < p.val.2) :
      (C.coeff p).1 = w (qW (B (x p.val.1) (x p.val.2))) := by
    as_aux_lemma =>
      change (if p.val.1 = p.val.2 then code (S (x p.val.1))
        else code (B (x p.val.1) (x p.val.2))).1 = _
      rw [ite_eq_right hp.ne, hcode_fst]
  have hChart : Nonempty (CentralThirdLayerChart C G) := by
    as_aux_lemma =>
      refine ⟨{
        z := Z
        y := Y
        x := x
        central_z := fun j => hcent (z j).property
        z_square := fun j => hsq _ (z j).property
        lower_comm := fun i j => commute_of_le_exponentTwoLayer hcent hsq le_sup_left le_rfl (y i) (y j)
        lower_square := ?_
        action_eq := ?_
        upper_square := ?_
        upper_comm := ?_
        generators := hgen }⟩
      · intro j
        change (Y j) ^ 2 = bitWord Z (e (U j)).toAdd
        rw [hZword]
        change (Y j) ^ 2 = (e.symm (e (U j)) : G)
        rw [e.symm_apply_apply]
      · intro i j
        change ⁅x i, (y j : G)⁆ = bitWord Z (c (qW (y j)) (qV (x i)))
        rw [hZword, hφ]
        exact thirdLayer_commutator_swap_of_exponent_two hsq (y j) (x i)
      · intro i
        change (x i) ^ 2 = centralThirdLayerWord Z Y (if i = i then code (S (x i)) else _)
        rw [ite_eq_left rfl, hcodeG]
      · intro p hp
        change ⁅x p.val.1, x p.val.2⁆ =
          centralThirdLayerWord Z Y (if p.val.1 = p.val.2 then _ else code (B (x p.val.1) (x p.val.2)))
        rw [ite_eq_right hp.ne, hcodeG]
  refine ⟨C, x, ?_, hV, hcoeff, ?_, hChart⟩
  · intro i j
    change c (qW (y j)) (qV (x i)) = _
    rw [hV, hW]
  · rintro ⟨⟨i, j, m⟩, ⟨hij, hjm⟩⟩
    have him := hij.trans hjm
    change c (w.symm (C.coeff ⟨(j, m), hjm.le⟩).1) (v.symm (Pi.single i 1)) +
      c (w.symm (C.coeff ⟨(i, m), him.le⟩).1) (v.symm (Pi.single j 1)) +
      c (w.symm (C.coeff ⟨(i, j), hij.le⟩).1) (v.symm (Pi.single m 1)) = 0
    rw [hcoeff _ hjm, hcoeff _ him, hcoeff _ hij, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← hV, ← hV, ← hV]
    exact elementaryThirdLayer_pairing_jacobi hcent e c hc (x i) (x j) (x m)

/-- A central third-layer chart carries the full action, the vector-valued
Jacobi relations, and actual commutator lifts for the strict coefficients. -/
theorem exists_centralThirdLayerChart_with_coefficient_lifts_of_coordinates
    {G : Type*} [Group G] {d k t : ℕ}
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin t → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin t → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      ∃ C : CentralThirdLayerRelatorData d k t,
        (∀ i j, C.action i j = c (w.symm (Pi.single j 1)) (v.symm (Pi.single i 1))) ∧
        (∀ p : Idx d, p.val.1 < p.val.2 → ∃ x y : G,
          (C.coeff p).1 = w (qW ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩)) ∧
        (∀ q : JacobiTriple d,
          c (w.symm (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1)
            (v.symm (Pi.single q.val.1 1)) +
          c (w.symm (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1)
            (v.symm (Pi.single q.val.2.1 1)) +
          c (w.symm (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1)
            (v.symm (Pi.single q.val.2.2 1)) = 0) ∧
        Nonempty (CentralThirdLayerChart C G) := by
  dsimp only
  intro e c hc
  obtain ⟨C, x, hA, _, hcoeff, hJac, hChart⟩ :=
    exists_centralThirdLayerChart_with_strict_basis_coefficients_of_coordinates v w hcent e c hc
  exact ⟨C, hA, fun p hp => ⟨x p.val.1, x p.val.2, hcoeff p hp⟩, hJac, hChart⟩

/-- Central third-layer coordinates give a chart carrying the full action
and the vector-valued Jacobi relations. -/
theorem exists_centralThirdLayerChart_with_jacobi_of_coordinates
    {G : Type*} [Group G] {d k t : ℕ}
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin t → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin t → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      ∃ C : CentralThirdLayerRelatorData d k t,
        (∀ i j, C.action i j = c (w.symm (Pi.single j 1)) (v.symm (Pi.single i 1))) ∧
        (∀ q : JacobiTriple d,
          c (w.symm (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1)
            (v.symm (Pi.single q.val.1 1)) +
          c (w.symm (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1)
            (v.symm (Pi.single q.val.2.1 1)) +
          c (w.symm (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1)
            (v.symm (Pi.single q.val.2.2 1)) = 0) ∧
        Nonempty (CentralThirdLayerChart C G) := by
  dsimp only
  intro e c hc
  obtain ⟨C, hA, _, hjac, hChart⟩ :=
    exists_centralThirdLayerChart_with_coefficient_lifts_of_coordinates v w hcent e c hc
  exact ⟨C, hA, hjac, hChart⟩

/-- A normalized scalar coordinate of the third-layer pairing imposes the
Jacobi equations on the quotient coefficients of a central-layer chart. -/
theorem exists_centralThirdLayer_diagonalChart_with_action_of_coordinates
    {G : Type*} [Group G] {d k t r : ℕ} (l : Fin t) (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin t → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin t → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) l = diagonalCommutatorPairing hk i (w a)) →
      ∃ C : CentralThirdLayerRelatorData d k t,
        (∀ i j, C.action i j = c (w.symm (Pi.single j 1)) (v.symm (Pi.single i 1))) ∧
        (∀ i j, C.action i j l = diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
        jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (C.coeff p).1) = 0 ∧
        Nonempty (CentralThirdLayerChart C G) := by
  dsimp only
  intro e c hc hd
  obtain ⟨C, hA, hjac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  refine ⟨C, hA, ?_, ?_, hChart⟩
  · intro i j
    rw [hA, hd, LinearEquiv.apply_symm_apply]
  · funext q
    change diagonalCommutatorPairing hk q.val.1 (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      diagonalCommutatorPairing hk q.val.2.1
        (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      diagonalCommutatorPairing hk q.val.2.2 (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simpa only [Pi.add_apply, Pi.zero_apply, hd, LinearEquiv.apply_symm_apply] using congrFun (hjac q) l

/-- A normalized scalar coordinate of the third-layer pairing imposes the
Jacobi equations on the quotient coefficients of a central-layer chart. -/
theorem exists_centralThirdLayer_diagonalChart_of_coordinates
    {G : Type*} [Group G] {d k t r : ℕ} (l : Fin t) (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin t → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin t → ZMod 2)),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) l = diagonalCommutatorPairing hk i (w a)) →
      ∃ C : CentralThirdLayerRelatorData d k t,
        (∀ i j, C.action i j l = diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
        jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (C.coeff p).1) = 0 ∧
        Nonempty (CentralThirdLayerChart C G) := by
  dsimp only
  intro e c hc hd
  obtain ⟨C, _, hA, hJac, hChart⟩ :=
    exists_centralThirdLayer_diagonalChart_with_action_of_coordinates l hk v w hcent e c hc hd
  exact ⟨C, hA, hJac, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_centralThirdLayer_diagonalChart_of_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_centralThirdLayer_diagonalChart_of_coordinates
