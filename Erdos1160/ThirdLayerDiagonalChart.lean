module

public import Erdos1160.ThirdLayerNormalizedCoordinates
public import Erdos1160.ThirdLayerUpperCoefficients
public import Erdos1160.HigmanThirdLayerJacobiCount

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

set_option maxHeartbeats 1200000 in
/-- Recover the binary upper coefficients from the chosen first quotient basis. -/
theorem exists_diagonalJacobiChart_of_coordinates_with_upper_coefficients {G : Type*} [Group G] {d k r : ℕ} (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a)) →
      ∃ C : ThirdLayerRelatorData d k, DiagonalJacobiRelators hk C ∧ ∃ X : ThirdLayerChart C G,
        (∀ i, v (qV (X.x i)) = Pi.single i 1) ∧
          ∀ p, (C.coeff p).1 = w (thirdLayerUpperCoefficient X.x p) := by
  dsimp only
  intro e c hc hd
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hKR : K ≤ R := exponentTwoLayer_le R
  let qV (x : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let q := QuotientGroup.mk' (K.subgroupOf R)
  let qW (y : R) : ExponentTwoLayerSpace R := Additive.ofMul (q y)
  have hP3 : Nat.card K = 2 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  have hcent : K ≤ center G := normal_card_two_le_center K hP3
  have hRK : ⁅R, ⊤⁆ ≤ K := le_sup_left
  have hsq (a : G) (ha : a ∈ K) : a ^ 2 = 1 := by
    let a' : K := ⟨a, ha⟩
    have h : a' ^ 2 = 1 := (congrArg (fun k : ℕ => a' ^ k) hP3.symm).trans pow_card_eq_one'
    exact congrArg Subtype.val h
  obtain ⟨x, y, z, hx, hy, hz, hword, _, hgen⟩ := exists_thirdLayer_normalized_coordinates v w e
  let Z : G := z
  let Y (j : Fin k) : G := y j
  let T : ThirdLayerCoordinate k → R := fun p => bitWord y p.1 * (Subgroup.inclusion hKR z) ^ p.2.val
  let code := (Equiv.ofBijective T hword).symm
  have hcode (a : R) : T (code a) = a := (Equiv.ofBijective T hword).apply_symm_apply a
  have hword_val (p : ThirdLayerCoordinate k) : (T p : G) = thirdLayerWord Z Y p := by
    change R.subtype (bitWord y p.1 * (Subgroup.inclusion hKR z) ^ p.2.val) = _
    rw [map_mul, map_ordered_word, map_pow]
    rfl
  have hcode_val (a : R) : thirdLayerWord Z Y (code a) = a := (hword_val (code a)).symm.trans (congrArg (fun r : R => (r : G)) (hcode a))
  let π : R →* Multiplicative (Fin k → ZMod 2) := w.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp q
  have hπ (a : R) : π a = Multiplicative.ofAdd (w (qW a)) := rfl
  have hπy (j : Fin k) : π (y j) = Multiplicative.ofAdd (Pi.single j 1) := by rw [hπ, hy j]
  have hπz : π (Subgroup.inclusion hKR z) = 1 := by
    have hz' : (Subgroup.inclusion hKR z : R) ∈ q.ker := by
      rw [show q.ker = K.subgroupOf R from QuotientGroup.ker_mk' _]
      exact z.property
    change w.toLinearMap.toAddMonoidHom.toMultiplicativeRight (q (Subgroup.inclusion hKR z)) = 1
    rw [show q (Subgroup.inclusion hKR z) = 1 from hz', map_one]
  have hπT (p : ThirdLayerCoordinate k) : π (T p) = Multiplicative.ofAdd p.1 := by
    change π (bitWord y p.1 * (Subgroup.inclusion hKR z) ^ p.2.val) = _
    rw [map_mul, map_pow, hπz, one_pow, mul_one, map_bitWord_coordinates π y hπy]
  have hcode_fst (a : R) : (code a).1 = w (qW a) := by
    apply Multiplicative.ofAdd.injective
    rw [← hπT, hcode, hπ]
  let B (a b : G) : R := ⟨⁅a, b⁆, ambient_commutator_mem_second a b⟩
  let U (j : Fin k) : K := ⟨(Y j) ^ 2, square_mem_exponentTwoLayer (y j).property⟩
  let C : ThirdLayerRelatorData d k :=
    { coeff := fun p => code (thirdLayerUpperRelator x p)
      lowerSquare := fun j => (e (U j)).toAdd
      action := fun i j => diagonalCommutatorPairing hk i (Pi.single j 1) }
  have hCfst (p : Idx d) : (C.coeff p).1 = w (thirdLayerUpperCoefficient x p) :=
    hcode_fst (thirdLayerUpperRelator x p)
  let E : Multiplicative (ZMod 2) →* G := K.subtype.comp e.symm.toMonoidHom
  let φ (a : ZMod 2) := E (Multiplicative.ofAdd a)
  have hpow (a : ZMod 2) : Z ^ a.val = φ a := by
    rcases zmod_two_cases a with rfl | rfl
    · rw [ZMod.val_zero, pow_zero]
      exact E.map_one.symm
    · have hZ : Z = φ 1 := by
        change (z : G) = (e.symm (Multiplicative.ofAdd 1) : G)
        rw [← hz, e.symm_apply_apply]
      have hval : (1 : ZMod 2).val = 1 := by decide
      rw [hval, pow_one, hZ]
  have hdiag (i : Fin d) (a : R) : diagonalCommutatorPairing hk i (w (qW a)) = c (qW a) (qV (x i)) := by
    have hv : qV (x i) = v.symm (Pi.single i 1) := by
      apply v.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hx i
    rw [hv, hd]
  have hφ (a : R) (u : G) : φ (c (qW a) (qV u)) = ⁅(a : G), u⁆ := hc a u
  have hflip (a : R) (u : G) : ⁅u, (a : G)⁆ = ⁅(a : G), u⁆ := by
    have h := hsq _ (hRK (commutator_mem_commutator a.property (mem_top u)))
    have hinv := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h)
    exact (commutatorElement_inv (a : G) u).symm.trans hinv
  have hcoeff (p : Idx d) (hp : p.val.1 < p.val.2) :
      (C.coeff p).1 = w (qW (B (x p.val.1) (x p.val.2))) := by
    change (code (thirdLayerUpperRelator x p)).1 = _
    rw [hcode_fst, thirdLayerUpperRelator, ite_eq_right hp.ne]
  have hqflip (a b : G) : qW (B a b) = qW (B b a) := by
    change Additive.ofMul (q (B a b)) = Additive.ofMul (q (B b a))
    have he : B a b = (B b a)⁻¹ := Subtype.ext (commutatorElement_inv b a).symm
    rw [he, map_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using exponentTwoLayerQuotient_sq R (q (B b a)))
  have hjac : jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (C.coeff p).1) = 0 := by
    funext t
    rcases t with ⟨⟨i, j, l⟩, ⟨hij, hjl⟩⟩
    have hil := hij.trans hjl
    change diagonalCommutatorPairing hk i (C.coeff ⟨(j, l), hjl.le⟩).1 +
      diagonalCommutatorPairing hk j (C.coeff ⟨(i, l), hil.le⟩).1 +
      diagonalCommutatorPairing hk l (C.coeff ⟨(i, j), hij.le⟩).1 = 0
    rw [hcoeff _ hjl, hcoeff _ hil, hcoeff _ hij, hdiag, hdiag, hdiag, hqflip (x i) (x l)]
    apply Subtype.val_injective.comp (e.symm.injective.comp Multiplicative.ofAdd.injective)
    change φ (_ + _ + _) = φ 0
    have hm (a b : ZMod 2) : φ (a + b) = φ a * φ b := E.map_mul _ _
    rw [hm, hm, show φ 0 = 1 from E.map_one, hφ, hφ, hφ]
    exact thirdLayer_commutator_jacobi hP3 (x i) (x j) (x l)
  let X : ThirdLayerChart C G :=
    { z := Z
      y := Y
      x := x
      central_z := hcent z.property
      z_square := hsq _ z.property
      lower_comm := fun i j => commute_of_le_exponentTwoLayer hcent hsq hRK le_rfl (y i) (y j)
      lower_square := by
        intro j
        change (Y j) ^ 2 = Z ^ (e (U j)).toAdd.val
        rw [hpow]
        change (Y j) ^ 2 = (e.symm (e (U j)) : G)
        rw [e.symm_apply_apply]
      action_eq := by
        intro i j
        change ⁅x i, (y j : G)⁆ = Z ^ (diagonalCommutatorPairing hk i (Pi.single j 1)).val
        rw [hpow, ← hy j, hdiag, hφ, hflip]
      upper_square := by
        intro i
        change (x i) ^ 2 = thirdLayerWord Z Y (code (thirdLayerUpperRelator x ⟨(i, i), le_rfl⟩))
        rw [hcode_val]
        simp [thirdLayerUpperRelator]
      upper_comm := by
        intro p hp
        change ⁅x p.val.1, x p.val.2⁆ = thirdLayerWord Z Y (code (thirdLayerUpperRelator x p))
        rw [hcode_val, thirdLayerUpperRelator, ite_eq_right hp.ne]
      generators := by
        apply hgen
        · intro i
          exact subset_closure ⟨i.natAdd (k + 1), by simp [thirdLayerGenerators]⟩
        · intro j
          exact subset_closure ⟨j.succ.castAdd d, by simp [Y, thirdLayerGenerators]⟩
        · exact subset_closure ⟨(0 : Fin (k + 1)).castAdd d, by simp [Z, thirdLayerGenerators]⟩ }
  exact ⟨C, ⟨rfl, hjac⟩, X, hx, hCfst⟩

/-- A diagonalized third-layer commutator pairing yields relator data
whose quotient coefficients satisfy the Jacobi equations. -/
theorem exists_diagonalJacobiChart_of_coordinates {G : Type*} [Group G] {d k r : ℕ} (hk : r ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW y) (qV x)))) : G) = ⁅(y : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a)) →
      ∃ C : ThirdLayerRelatorData d k, DiagonalJacobiRelators hk C ∧ Nonempty (ThirdLayerChart C G) := by
  dsimp only
  intro e c hc hd
  obtain ⟨C, hC, X, _, _⟩ :=
    exists_diagonalJacobiChart_of_coordinates_with_upper_coefficients hk v w e c hc hd
  exact ⟨C, hC, ⟨X⟩⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_diagonalJacobiChart_of_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_diagonalJacobiChart_of_coordinates

/-- info: 'Erdos1160.Higman.exists_diagonalJacobiChart_of_coordinates_with_upper_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_diagonalJacobiChart_of_coordinates_with_upper_coefficients
