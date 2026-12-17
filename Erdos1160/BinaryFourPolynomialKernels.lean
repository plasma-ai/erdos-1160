module

public import Erdos1160.BinaryFourConjugacyCover
public import Erdos1160.BinaryFourPolynomialData
public import Erdos1160.BinaryPackedRows
public import Erdos1160.HigmanQuadraticConjugacy

/-!
# Polynomial kernels in the four-dimensional quadratic action

Each standard quadratic basis vector has a packed binary image. The
echelon certificates bound the number of dual polynomial kernel elements
by the number of assignments to their free entries.
-/

@[expose] public section

open Finset Erdos1160.BinaryPivot

namespace Erdos1160.Higman

private abbrev V := Idx 4 → ZMod 2
private abbrev D := Module.Dual (ZMod 2) V

private def indexPairs : Fin 10 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

private def idx (p : Fin 10) : Idx 4 := ⟨indexPairs p, by revert p; decide +kernel⟩

private theorem idx_injective : Function.Injective idx := by
  unfold Function.Injective
  decide +kernel

private theorem idx_surjective : Function.Surjective idx := by
  unfold Function.Surjective
  decide +kernel

private noncomputable def eIdx : Fin 10 ≃ Idx 4 := Equiv.ofBijective idx ⟨idx_injective, idx_surjective⟩

private def basisVector (j : Fin 10) : V := Pi.single (idx j) 1

private def std (j : Fin 4) : BinaryFourSource := Pi.single j 1

private def quadraticBasis (p : Idx 4) : V :=
  let v := std p.val.1
  let w := std p.val.2
  if p.val.1 = p.val.2 then quadraticCoordinates v
  else quadraticCoordinates (v + w) - quadraticCoordinates v - quadraticCoordinates w

private theorem quadraticBasis_eq (j : Fin 10) : quadraticBasis (idx j) = basisVector j := by
  revert j
  decide +kernel

private def imageQuadraticBasis (A : BinaryFourSource → BinaryFourSource) (p : Idx 4) : V :=
  let v := std p.val.1
  let w := std p.val.2
  if p.val.1 = p.val.2 then quadraticCoordinates (A v)
  else quadraticCoordinates (A (v + w)) - quadraticCoordinates (A v) - quadraticCoordinates (A w)

private noncomputable def quadAction (i : Fin 14) : Module.End (ZMod 2) V :=
  (quadraticCoordinateEquiv (binaryFourRepresentative i)).toLinearMap

private theorem packed_basis_check (i : Fin 14) (j k : Fin 10) :
    imageQuadraticBasis (binaryFourApplyColumns (binaryFourColumns i)) (idx j) (idx k) =
      bit (binaryFourQuadraticColumns i j) k := by
  revert i j k
  decide +kernel

private theorem quad_action_basis_fin (i : Fin 14) (j k : Fin 10) :
    quadAction i (basisVector j) (idx k) = bit (binaryFourQuadraticColumns i j) k := by
  have h := quadraticBasis_eq j
  rw [← h]
  have he : quadAction i (quadraticBasis (idx j)) =
      imageQuadraticBasis (binaryFourRepresentative i) (idx j) := by
    unfold quadraticBasis imageQuadraticBasis quadAction
    split <;> simp only [map_sub, LinearEquiv.coe_toLinearMap, quadraticCoordinateEquiv_apply]
  rw [he]
  exact packed_basis_check i j k

private noncomputable def unpack (code : ℕ) : V := fun p => bit code (eIdx.symm p)

private theorem unpack_idx (code : ℕ) (j : Fin 10) : unpack code (idx j) = bit code j := by
  change bit code (eIdx.symm (eIdx j)) = _
  rw [Equiv.symm_apply_apply]

private theorem unpack_unit (j : Fin 10) : unpack (unit j) = basisVector j := by
  funext p
  obtain ⟨k, rfl⟩ := idx_surjective p
  rw [unpack_idx]
  simp only [basisVector, unit, bit, Nat.testBit_two_pow, decide_eq_true_eq, Fin.ext_iff,
    Pi.single_apply, idx_injective.eq_iff]
  by_cases h : j.val = k.val
  · simp [h]
  · simp [h, Ne.symm h]

private theorem sum_basis (x : V) :
    (∑ j : Fin 10, x (idx j) • basisVector j) = x := by
  funext p
  obtain ⟨k, rfl⟩ := idx_surjective p
  simp only [Finset.sum_apply]
  rw [sum_eq_single k]
  · simp [basisVector]
  · intro j _ hj
    simp [basisVector, idx_injective.ne hj]
  · exact fun hk => False.elim (hk (mem_univ k))

private def packedApply (i : Fin 14) (w : ℕ) : ℕ :=
  (∑ j : Fin 10, if w.testBit j.val then
    (⟨binaryFourQuadraticColumns i j⟩ : PackedRow) else 0).bits

private def entry (j : Fin 10) : PackedRow →+ ZMod 2 where
  toFun w := bit w.bits j
  map_zero' := by
    change bit 0 j = 0
    simp [bit]
  map_add' a b := bit_xor a.bits b.bits j

private theorem unpack_packedApply (i : Fin 14) (w : ℕ) :
    unpack (packedApply i w) = quadAction i (unpack w) := by
  funext p
  obtain ⟨k, rfl⟩ := idx_surjective p
  rw [unpack_idx]
  change entry k _ = _
  rw [map_sum, ← sum_basis (unpack w), map_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_smul, Pi.smul_apply, quad_action_basis_fin, unpack_idx]
  cases hw : w.testBit j.val <;> simp [hw, bit, entry]
  exact Nat.zero_testBit _

private theorem unpack_iterate (i : Fin 14) (p w : ℕ) :
    unpack (((packedApply i)^[p]) w) = (quadAction i ^ p) (unpack w) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', unpack_packedApply, ih, pow_succ', Module.End.mul_apply]

/-- The six polynomials needed for the binary three-dimensional target orbits. -/
def binaryFourPolynomialPowers (p : Fin 6) : Finset ℕ :=
  ![{0, 1}, {0, 2}, {0, 1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}] p

private def packedPoly (i : Fin 14) (p : Fin 6) (j : Fin 10) : ℕ :=
  (∑ k ∈ binaryFourPolynomialPowers p,
    (⟨((packedApply i)^[k]) (unit j)⟩ : PackedRow)).bits

private theorem unpack_packedPoly (i : Fin 14) (p : Fin 6) (j : Fin 10) :
    unpack (packedPoly i p j) = (∑ k ∈ binaryFourPolynomialPowers p, quadAction i ^ k) (basisVector j) := by
  funext x
  obtain ⟨k, rfl⟩ := idx_surjective x
  rw [unpack_idx]
  change entry k _ = _
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro l _
  change bit (((packedApply i)^[l]) (unit j)) k = ((quadAction i ^ l) (basisVector j)) (idx k)
  rw [← unpack_unit j, ← unpack_iterate, unpack_idx]

private def packedEquation (i : Fin 14) (p : Fin 6) (row : ℕ) : ℕ :=
  if h : row < 10 then packedPoly i p ⟨row, h⟩ else 0

/-- The number of free coordinates verified for a dual polynomial kernel. -/
def binaryFourKernelNullity (i : Fin 14) (p : Fin 6) : ℕ :=
  (binaryFourPolynomialCertificate i p).1.length

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem polynomialCertificate_ok (i : Fin 14) (p : Fin 6) :
    BinaryEchelon.check (binaryFourPolynomialCertificate i p).1
      (binaryFourPolynomialCertificate i p).2 (packedEquation i p) = true := by
  revert i p
  decide +kernel

private theorem evaluate_unpack (ℓ : D) (w : ℕ) :
    ℓ (unpack w) = rowValue (fun j => ℓ (basisVector j)) w := by
  have h := sum_basis (unpack w)
  calc
    ℓ (unpack w) = ℓ (∑ j : Fin 10, unpack w (idx j) • basisVector j) := congrArg ℓ h.symm
    _ = _ := by
      rw [map_sum, rowValue]
      apply sum_congr rfl
      intro j _
      rw [map_smul, unpack_idx]
      cases hw : w.testBit j.val <;> simp [bit, hw]

private theorem dual_power_eval (i : Fin 14) (k : ℕ) (ℓ : D) (x : V) :
    ((quadAction i).dualMap ^ k) ℓ x = ℓ ((quadAction i ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    exact ih _

private theorem card_representative_polynomial_ker (i : Fin 14) (p : Fin 6) :
    Nat.card (LinearMap.ker (∑ k ∈ binaryFourPolynomialPowers p, (quadAction i).dualMap ^ k)) ≤
      2 ^ binaryFourKernelNullity i p := by
  classical
  let : Finite D := Finite.of_injective (fun ℓ : D => (ℓ : V → ZMod 2)) DFunLike.coe_injective
  let K := LinearMap.ker (∑ k ∈ binaryFourPolynomialPowers p, (quadAction i).dualMap ^ k)
  let assignment (ℓ : K) (j : Fin 10) := ℓ.val (basisVector j)
  have he (ℓ : K) (r : ℕ) : rowValue (assignment ℓ) (packedEquation i p r) = 0 := by
    by_cases hr : r < 10
    · let j : Fin 10 := ⟨r, hr⟩
      rw [packedEquation, dite_eq_left hr]
      change rowValue (fun j => ℓ.val (basisVector j)) (packedPoly i p j) = 0
      rw [← evaluate_unpack, unpack_packedPoly, LinearMap.sum_apply, map_sum]
      simp_rw [← dual_power_eval]
      have hk := LinearMap.congr_fun (LinearMap.mem_ker.mp ℓ.property) (basisVector j)
      simpa only [LinearMap.sum_apply, LinearMap.zero_apply] using hk
    · simp [packedEquation, hr, rowValue_zero]
  have hk (ℓ : K) :
      ∃ z : Fin (2 ^ binaryFourKernelNullity i p), ∀ j,
        assignment ℓ j = bit ((Data.mk (binaryFourPolynomialCertificate i p).1 #[]).code z.val) j :=
    BinaryEchelon.complete _ _ _ (polynomialCertificate_ok i p) (assignment ℓ) (he ℓ)
  let encode (ℓ : K) : Fin (2 ^ binaryFourKernelNullity i p) := (hk ℓ).choose
  have hi : Function.Injective encode := by
    intro ℓ m hm
    apply Subtype.ext
    apply (Pi.basisFun (ZMod 2) (Idx 4)).ext
    intro r
    obtain ⟨j, rfl⟩ := idx_surjective r
    rw [Pi.basisFun_apply]
    change assignment ℓ j = assignment m j
    have hl : assignment ℓ j =
        bit ((Data.mk (binaryFourPolynomialCertificate i p).1 #[]).code (encode ℓ).val) j :=
      (hk ℓ).choose_spec j
    have hr : assignment m j =
        bit ((Data.mk (binaryFourPolynomialCertificate i p).1 #[]).code (encode m).val) j :=
      (hk m).choose_spec j
    rw [hl, hr, hm]
  exact (Nat.card_le_card_of_injective encode hi).trans_eq (Nat.card_fin _)

/-- The checked binary elimination rows bound each representative's dual polynomial kernel. -/
theorem card_binaryFour_representative_dual_polynomial_ker_le (i : Fin 14) (p : Fin 6) :
    Nat.card (LinearMap.ker (∑ k ∈ binaryFourPolynomialPowers p,
      ((quadraticCoordinateEquiv (binaryFourRepresentative i)).toLinearMap.dualMap) ^ k)) ≤
        2 ^ binaryFourKernelNullity i p :=
  card_representative_polynomial_ker i p

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_binaryFour_representative_dual_polynomial_ker_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_binaryFour_representative_dual_polynomial_ker_le
