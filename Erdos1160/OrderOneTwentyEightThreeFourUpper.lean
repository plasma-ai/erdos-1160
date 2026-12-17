module

public import Erdos1160.BinaryThreeTargetOrbitCounts
public import Erdos1160.HigmanQuadraticKernelConjugacy
import Erdos1160.BinaryPivotCertificate
import Mathlib.Tactic.FinCases

/-!
# An upper bound for the rank-three Higman classes at order 128

Each invariant plane in the quadratic coordinate space has six ordered
bases. Counting those bases for the six binary source representatives
bounds the corresponding Burnside terms.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

private abbrev W := Idx 3 → ZMod 2
private abbrev U := Fin 2 → ZMod 2
private abbrev std (j : Fin 3) : BinaryThreeVector := Pi.single j 1

private def imageBasis (A : BinaryThreeVector → BinaryThreeVector) (p : Idx 3) : W :=
  let x := std p.val.1
  let y := std p.val.2
  if p.val.1 = p.val.2 then quadraticCoordinates (A x)
  else quadraticCoordinates (A (x + y)) - quadraticCoordinates (A x) - quadraticCoordinates (A y)

private theorem imageBasis_id : ∀ p : Idx 3, imageBasis id p = Pi.single p 1 := by
  decide +kernel

private def representativeQuadMap (i : Fin 6) : W →ₗ[ZMod 2] W :=
  Fintype.linearCombination (ZMod 2)
    (imageBasis (binaryThreeCodeMap (binaryThreeRepCode i)))

private theorem representativeQuadMap_eq (i : Fin 6) :
    representativeQuadMap i = (quadraticCoordinateEquiv (binaryThreeRepresentative i)).toLinearMap := by
  apply (Pi.basisFun (ZMod 2) (Idx 3)).ext
  intro p
  rw [Pi.basisFun_apply]
  have hleft : representativeQuadMap i (Pi.single p 1) =
      imageBasis (binaryThreeCodeMap (binaryThreeRepCode i)) p := by
    rw [representativeQuadMap, Fintype.linearCombination_apply_single, one_smul]
  rw [hleft]
  have hright : quadraticCoordinateEquiv (binaryThreeRepresentative i) (imageBasis id p) =
      imageBasis (binaryThreeRepresentative i) p := by
    unfold imageBasis
    split <;> simp only [id_eq, map_sub, quadraticCoordinateEquiv_apply]
  rw [imageBasis_id] at hright
  change imageBasis (binaryThreeRepresentative i) p =
    quadraticCoordinateEquiv (binaryThreeRepresentative i) (Pi.single p 1)
  exact hright.symm

private abbrev inPlane {V : Type*} [AddZeroClass V] (x y z : V) : Prop :=
  z = 0 ∨ z = x ∨ z = y ∨ z = x + y

private instance inPlaneDecidable {V : Type*} [AddZeroClass V] [DecidableEq V]
    (x y z : V) : Decidable (inPlane x y z) := by
  change Decidable (z = 0 ∨ z = x ∨ z = y ∨ z = x + y)
  infer_instance

private abbrev GoodPair (i : Fin 6) :=
  {p : W × W // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
    inPlane p.1 p.2 (representativeQuadMap i p.1) ∧
    inPlane p.1 p.2 (representativeQuadMap i p.2)}

private def cap (i : Fin 6) : ℕ := ![651, 59, 7, 6, 0, 0] i

private def position (p : Idx 3) : Fin 6 :=
  if p.val.1 = 0 then ⟨p.val.2.val, by omega⟩
  else if p.val.1 = 1 then if p.val.2 = 1 then 3 else 4 else 5

private def readQ (w : ℕ) : W := fun p => Erdos1160.BinaryPivot.bit w (position p)

private def writeQ (v : W) : ℕ :=
  ∑ p : Idx 3, 2 ^ (position p).val * (v p).val

private theorem writeQ_lt : ∀ v : W, writeQ v < 64 := by
  decide +kernel

private theorem read_write_q : ∀ v : W, readQ (writeQ v) = v := by
  decide +kernel

private theorem write_read_q_small : ∀ w : Fin 64, writeQ (readQ w.val) = w.val := by
  decide +kernel

private def wordToPlane : Fin 64 ≃ W where
  toFun w := readQ w.val
  invFun v := ⟨writeQ v, writeQ_lt v⟩
  left_inv w := Fin.ext (write_read_q_small w)
  right_inv v := read_write_q v

private theorem wordToPlane_zero : wordToPlane 0 = 0 := by
  funext p
  simp [wordToPlane, readQ, Erdos1160.BinaryPivot.bit]

private def wordAdd (x y : Fin 64) : Fin 64 :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 6) x.isLt y.isLt⟩

private theorem wordToPlane_add (x y : Fin 64) :
    wordToPlane (wordAdd x y) = wordToPlane x + wordToPlane y := by
  funext p
  exact Erdos1160.BinaryPivot.bit_xor x.val y.val (position p)

private def packedColumns (i : Fin 6) : Fin 6 → ℕ :=
  ![![1, 2, 4, 8, 16, 32], ![8, 2, 16, 1, 4, 32],
    ![32, 4, 16, 37, 22, 56], ![1, 4, 6, 32, 16, 56],
    ![32, 4, 16, 37, 18, 8], ![32, 4, 16, 1, 6, 56]] i

private def packedApply (i : Fin 6) (w : Fin 64) : Fin 64 :=
  Fin.ofNat 64 (Erdos1160.BinaryPivot.xorWords
    (List.ofFn fun j : Fin 6 => if w.val.testBit j.val then packedColumns i j else 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem wordToPlane_packedApply (i : Fin 6) (w : Fin 64) :
    wordToPlane (packedApply i w) = representativeQuadMap i (wordToPlane w) := by
  revert w
  fin_cases i <;> decide +kernel

private abbrev wordPlane (x y z : Fin 64) : Prop :=
  z = 0 ∨ z = x ∨ z = y ∨ z = wordAdd x y

private theorem wordPlane_iff (x y z : Fin 64) :
    wordPlane x y z ↔ inPlane (wordToPlane x) (wordToPlane y) (wordToPlane z) := by
  simp only [wordPlane, inPlane, ← wordToPlane_zero, ← wordToPlane_add,
    wordToPlane.injective.eq_iff]

private abbrev PackedGoodPair (i : Fin 6) :=
  {p : Fin 64 × Fin 64 // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
    wordPlane p.1 p.2 (packedApply i p.1) ∧ wordPlane p.1 p.2 (packedApply i p.2)}

private def goodPairEquiv (i : Fin 6) : PackedGoodPair i ≃ GoodPair i :=
  (wordToPlane.prodCongr wordToPlane).subtypeEquiv fun p => by
    change _ ↔ wordToPlane p.1 ≠ 0 ∧ wordToPlane p.2 ≠ 0 ∧
      wordToPlane p.1 ≠ wordToPlane p.2 ∧
      inPlane (wordToPlane p.1) (wordToPlane p.2) (representativeQuadMap i (wordToPlane p.1)) ∧
      inPlane (wordToPlane p.1) (wordToPlane p.2) (representativeQuadMap i (wordToPlane p.2))
    rw [← wordToPlane_packedApply, ← wordToPlane_packedApply]
    simp only [← wordPlane_iff, ← wordToPlane_zero, wordToPlane.injective.ne_iff]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem card_goodPair (i : Fin 6) : Nat.card (GoodPair i) = 6 * cap i := by
  rw [← Nat.card_congr (goodPairEquiv i), Nat.card_eq_fintype_card]
  fin_cases i <;> decide +kernel

private abbrev BasisPair (N : Submodule (ZMod 2) W) :=
  {p : N × N // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}

private noncomputable def planeCoordinates (N : Submodule (ZMod 2) W)
    (hN : Module.finrank (ZMod 2) N = 2) : N ≃ₗ[ZMod 2] U :=
  LinearEquiv.ofFinrankEq _ _ (by rw [hN, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

private theorem card_basisPair (N : Submodule (ZMod 2) W)
    (hN : Module.finrank (ZMod 2) N = 2) : Nat.card (BasisPair N) = 6 := by
  let e := planeCoordinates N hN
  let e' := e.toEquiv.prodCongr e.toEquiv
  let t := e'.subtypeEquiv
    (p := fun p : N × N => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)
    (q := fun p : U × U => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) fun p => by
      change _ ↔ e p.1 ≠ 0 ∧ e p.2 ≠ 0 ∧ e p.1 ≠ e p.2
      rw [← e.map_zero]
      simp only [e.injective.ne_iff]
  rw [Nat.card_congr t, Nat.card_eq_fintype_card]
  decide +kernel

private theorem binary_plane_cover : ∀ x y z : U, x ≠ 0 → y ≠ 0 → x ≠ y → inPlane x y z := by
  have h : ∀ p : U × U × U, p.1 ≠ 0 → p.2.1 ≠ 0 → p.1 ≠ p.2.1 →
      p.2.2 = 0 ∨ p.2.2 = p.1 ∨ p.2.2 = p.2.1 ∨ p.2.2 = p.1 + p.2.1 := by
    decide +kernel
  exact fun x y z => h (x, y, z)

private theorem plane_cover {N : Submodule (ZMod 2) W}
    (hN : Module.finrank (ZMod 2) N = 2) (p : BasisPair N) (z : N) :
    inPlane p.val.1.val p.val.2.val z.val := by
  let e := planeCoordinates N hN
  have h := binary_plane_cover (e p.val.1) (e p.val.2) (e z)
    ((not_congr e.map_eq_zero_iff).mpr p.property.1)
    ((not_congr e.map_eq_zero_iff).mpr p.property.2.1) (e.injective.ne p.property.2.2)
  simp only [inPlane, e.map_eq_zero_iff, ← e.map_add, e.injective.eq_iff] at h
  rcases h with h | h | h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (Or.inl (congrArg Subtype.val h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))

private theorem plane_span {N : Submodule (ZMod 2) W}
    (hN : Module.finrank (ZMod 2) N = 2) (p : BasisPair N) :
    N = Submodule.span (ZMod 2) ({p.val.1.val, p.val.2.val} : Set W) := by
  let S := Submodule.span (ZMod 2) ({p.val.1.val, p.val.2.val} : Set W)
  have hx : p.val.1.val ∈ S := Submodule.subset_span (by simp)
  have hy : p.val.2.val ∈ S := Submodule.subset_span (by simp)
  apply le_antisymm
  · intro z hz
    change z ∈ S
    have h : inPlane p.val.1.val p.val.2.val z := plane_cover hN p ⟨z, hz⟩
    rcases h with hz' | hz' | hz' | hz'
    · rw [hz']
      exact S.zero_mem
    · rwa [hz']
    · rwa [hz']
    · rw [hz']
      exact S.add_mem hx hy
  · apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact p.val.1.property
    · exact p.val.2.property

private theorem invariant_kernel_dim {A : AddAut BinaryThreeVector}
    (N : InvariantQuadraticKernel 3 4 A) : Module.finrank (ZMod 2) N.val = 2 := by
  have h := N.val.finrank_quotient_add_finrank
  rw [N.property.2.some.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_idx] at h
  omega

private theorem representative_kernel_upper (i : Fin 6) :
    Nat.card (InvariantQuadraticKernel 3 4 (binaryThreeRepresentative i)) ≤ cap i := by
  classical
  let X := InvariantQuadraticKernel 3 4 (binaryThreeRepresentative i)
  let B (N : X) := BasisPair N.val
  let : Finite X := Finite.of_injective (fun N : X => (N.val : Set W))
    (SetLike.coe_injective.comp Subtype.val_injective)
  let : Fintype X := Fintype.ofFinite _
  let : Finite (GoodPair i) := Finite.of_injective Subtype.val Subtype.val_injective
  let encode (q : Σ N : X, B N) : GoodPair i := by
    obtain ⟨N, p⟩ := q
    let x := p.val.1.val
    let y := p.val.2.val
    have hx : x ≠ 0 := fun h => p.property.1 (Subtype.ext h)
    have hy : y ≠ 0 := fun h => p.property.2.1 (Subtype.ext h)
    have hxy : x ≠ y := fun h => p.property.2.2 (Subtype.ext h)
    have hm (z : N.val) : representativeQuadMap i z.val ∈ N.val := by
      let T := (quadraticCoordinateEquiv (binaryThreeRepresentative i)).toLinearMap
      have hz : representativeQuadMap i z.val = T z.val := by rw [representativeQuadMap_eq]
      have hmap : representativeQuadMap i z.val ∈ N.val.map T :=
        ⟨z.val, z.property, hz.symm⟩
      exact N.property.1.le hmap
    exact ⟨(x, y), hx, hy, hxy, plane_cover (invariant_kernel_dim N) p ⟨_, hm p.val.1⟩,
      plane_cover (invariant_kernel_dim N) p ⟨_, hm p.val.2⟩⟩
  have hi : Function.Injective encode := by
    rintro ⟨N, p⟩ ⟨M, q⟩ h
    have hx : p.val.1.val = q.val.1.val := congrArg (fun x : GoodPair i => x.val.1) h
    have hy : p.val.2.val = q.val.2.val := congrArg (fun x : GoodPair i => x.val.2) h
    have hNM : N = M := Subtype.ext (by
      rw [plane_span (invariant_kernel_dim N) p, plane_span (invariant_kernel_dim M) q, hx, hy])
    subst M
    exact congrArg (Sigma.mk N) (Subtype.ext (Prod.ext (Subtype.ext hx) (Subtype.ext hy)))
  have hB (N : X) : Nat.card (B N) = 6 := card_basisPair _ (invariant_kernel_dim N)
  have h := Nat.card_le_card_of_injective encode hi
  rw [Nat.card_sigma, card_goodPair] at h
  simp only [hB, sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card] at h
  have hmul : 6 * Nat.card X ≤ 6 * cap i := (Nat.mul_comm _ _).trans_le h
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

open Classical in
/-- At most 15 spanning Higman classes at order 128 have dimensions (3, 4). -/
theorem order128_higman_three_four_classes_upper :
    ((spanning 3 4).image (hclass 3 4)).card ≤ 15 := by
  let : Finite (AddAut BinaryThreeVector) := finite_addAut 3
  let : Fintype (AddAut BinaryThreeVector) := Fintype.ofFinite _
  have h := sum_binaryThreeAut_le_of_representatives
    (fun A => Nat.card (InvariantQuadraticKernel 3 4 A)) cap (by
      intro i C
      let R := binaryThreeRepresentative i
      have hC : IsConj (Multiplicative.ofAdd R) (Multiplicative.ofAdd (C + R - C)) := by
        refine isConj_iff.mpr ⟨Multiplicative.ofAdd C, ?_⟩
        change C + R + -C = C + R - C
        rw [sub_eq_add_neg]
      rw [card_invariantQuadraticKernel_eq_of_isConj 4 hC.symm]
      exact representative_kernel_upper i)
  change quadraticInvariantKernelSum 3 4 ≤ _ at h
  rw [← spanning_classes_mul_glCard_eq_invariantKernelSum,
    show glCard 3 = 168 by decide +kernel,
    show (∑ i : Fin 6, binaryThreeClassSize i * cap i) = 2520 by decide +kernel] at h
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order128_higman_three_four_classes_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order128_higman_three_four_classes_upper
