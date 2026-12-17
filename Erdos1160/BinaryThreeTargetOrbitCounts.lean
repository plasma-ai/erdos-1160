module

public import Erdos1160.HigmanLinearAutOrder
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The six binary three-dimensional target classes

The code of a linear map is the list of its three basis images.
For an invertible code the unique preimage of each basis vector computes
its inverse. The finite conjugacy calculation uses only these codes.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Finset

abbrev BinaryThreeVector := Fin 3 → ZMod 2
abbrev BinaryThreeCode := Fin 3 → BinaryThreeVector

/-- Interpret the three low bits of a natural number as a binary vector. -/
def binaryThreeWord (n : ℕ) : BinaryThreeVector :=
  fun j => if n.testBit j.val then 1 else 0

/-- Convert the columns of a binary matrix to the represented linear map. -/
def binaryThreeCodeMap (c : BinaryThreeCode) : BinaryThreeVector →ₗ[ZMod 2] BinaryThreeVector :=
  Fintype.linearCombination (ZMod 2) c

@[simp]
theorem binaryThreeCodeMap_single (c : BinaryThreeCode) (j : Fin 3) :
    binaryThreeCodeMap c (Pi.single j 1) = c j := by
  rw [binaryThreeCodeMap, Fintype.linearCombination_apply_single, one_smul]

private def codeOf (A : AddAut BinaryThreeVector) : BinaryThreeCode :=
  fun j => A (Pi.single j 1)

private theorem codeMap_codeOf (A : AddAut BinaryThreeVector) (v : BinaryThreeVector) :
    binaryThreeCodeMap (codeOf A) v = A v := by
  have h : binaryThreeCodeMap (codeOf A) = A.toAddMonoidHom.toZModLinearMap 2 := by
    apply (Pi.basisFun (ZMod 2) (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply]
    exact binaryThreeCodeMap_single _ _
  exact DFunLike.congr_fun h v

private theorem codeOf_injective : Function.Injective codeOf := by
  intro A B h
  apply AddEquiv.ext
  intro v
  simpa only [codeMap_codeOf] using congrArg (fun c => binaryThreeCodeMap c v) h

/-- Codes of invertible binary matrices in dimension three. -/
def binaryThreeInvertibleCodes : Finset BinaryThreeCode :=
  univ.filter fun c => ∀ v : BinaryThreeVector, binaryThreeCodeMap c v = 0 → v = 0

private theorem codeOf_mem (A : AddAut BinaryThreeVector) : codeOf A ∈ binaryThreeInvertibleCodes :=
  mem_filter.mpr ⟨mem_univ _, fun v hv => A.injective ((codeMap_codeOf A v).symm.trans
    (hv.trans A.map_zero.symm))⟩

private theorem codeMap_injective {c : BinaryThreeCode} (hc : c ∈ binaryThreeInvertibleCodes) :
    Function.Injective (binaryThreeCodeMap c) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (mem_filter.mp hc).2)

/-- Interpret an invertible code as an additive automorphism. -/
noncomputable def binaryThreeDecode (c : BinaryThreeCode) (hc : c ∈ binaryThreeInvertibleCodes) :
    AddAut BinaryThreeVector :=
  (LinearEquiv.ofBijective (binaryThreeCodeMap c) ⟨by exact codeMap_injective hc,
    by exact LinearMap.injective_iff_surjective.mp (codeMap_injective hc)⟩).toAddEquiv

private theorem decode_apply (c : BinaryThreeCode) (hc : c ∈ binaryThreeInvertibleCodes)
    (v : BinaryThreeVector) : binaryThreeDecode c hc v = binaryThreeCodeMap c v := rfl

private theorem codeOf_decode (c : BinaryThreeCode) (hc : c ∈ binaryThreeInvertibleCodes) :
    codeOf (binaryThreeDecode c hc) = c := by
  funext j
  exact binaryThreeCodeMap_single c j

private theorem decode_codeOf (A : AddAut BinaryThreeVector) :
    binaryThreeDecode (codeOf A) (codeOf_mem A) = A :=
  codeOf_injective (codeOf_decode _ _)

/-- The columns of the six representatives. Their transposes are in cyclic block form. -/
def binaryThreeRepCode (i : Fin 6) : BinaryThreeCode :=
  ![![binaryThreeWord 1, binaryThreeWord 2, binaryThreeWord 4],
    ![binaryThreeWord 2, binaryThreeWord 1, binaryThreeWord 4],
    ![binaryThreeWord 4, binaryThreeWord 5, binaryThreeWord 6],
    ![binaryThreeWord 1, binaryThreeWord 4, binaryThreeWord 6],
    ![binaryThreeWord 4, binaryThreeWord 5, binaryThreeWord 2],
    ![binaryThreeWord 4, binaryThreeWord 1, binaryThreeWord 6]] i

private theorem repCode_mem : ∀ i : Fin 6, binaryThreeRepCode i ∈ binaryThreeInvertibleCodes := by
  decide +kernel

/-- The identity, two unipotent types, and the three types with an irreducible factor. -/
noncomputable def binaryThreeRepresentative (i : Fin 6) : AddAut BinaryThreeVector :=
  binaryThreeDecode (binaryThreeRepCode i) (by exact repCode_mem i)

theorem binaryThreeRepresentative_apply (i : Fin 6) (v : BinaryThreeVector) :
    binaryThreeRepresentative i v = binaryThreeCodeMap (binaryThreeRepCode i) v := rfl

private theorem codeOf_rep (i : Fin 6) : codeOf (binaryThreeRepresentative i) = binaryThreeRepCode i :=
  codeOf_decode _ _

/-- The cardinalities of the six target classes. -/
def binaryThreeClassSize (i : Fin 6) : ℕ := ![1, 21, 42, 56, 24, 24] i

private def targetCertificate (i : Fin 6) : List (Fin 512 × Fin 512) :=
  ![
    [(273, 273)],
    [(84, 161), (124, 225), (161, 98), (167, 249), (214, 177), (233, 106), (266, 273), (275, 281), (277, 169), (279, 185), (281, 282), (302, 241), (305, 114), (309, 233), (313, 122), (337, 172), (345, 410), (401, 116), (403, 345), (458, 337), (465, 124)],
    [(86, 425), (92, 226), (103, 489), (107, 233), (116, 394), (122, 169), (143, 473), (158, 242), (163, 225), (165, 337), (169, 370), (188, 305), (205, 345), (212, 313), (225, 314), (239, 330), (242, 161), (254, 401), (270, 409), (285, 234), (298, 185), (307, 241), (311, 465), (317, 458), (330, 340), (339, 348), (351, 250), (358, 266), (369, 426), (377, 482), (394, 396), (405, 369), (407, 481), (409, 412), (428, 273), (443, 249), (460, 281), (467, 460), (473, 468), (482, 177), (494, 417), (501, 377)],
    [(85, 330), (87, 346), (93, 335), (98, 415), (110, 339), (117, 331), (123, 470), (125, 334), (140, 351), (159, 461), (174, 395), (177, 401), (179, 407), (181, 403), (183, 405), (185, 409), (206, 477), (213, 474), (215, 458), (230, 397), (234, 478), (236, 342), (241, 473), (249, 465), (267, 204), (271, 412), (282, 140), (286, 396), (299, 340), (303, 460), (314, 348), (318, 468), (331, 207), (340, 266), (342, 394), (346, 142), (348, 270), (359, 459), (372, 271), (380, 267), (395, 205), (410, 143), (417, 273), (419, 277), (421, 279), (423, 275), (425, 337), (444, 467), (459, 206), (461, 286), (468, 410), (470, 282), (474, 141), (481, 345), (489, 281), (498, 285)],
    [(95, 489), (102, 425), (106, 169), (115, 233), (142, 409), (157, 377), (172, 273), (187, 225), (204, 281), (226, 161), (247, 465), (253, 369), (335, 473), (355, 249), (370, 177), (382, 401), (397, 345), (412, 305), (431, 481), (442, 185), (478, 417), (485, 337), (491, 241), (500, 313)],
    [(94, 417), (99, 225), (111, 481), (114, 161), (141, 337), (156, 305), (171, 233), (190, 409), (207, 465), (229, 345), (244, 313), (250, 169), (334, 401), (354, 177), (375, 473), (379, 249), (396, 273), (415, 489), (426, 185), (445, 369), (477, 377), (486, 425), (492, 281), (499, 241)]
  ] i

private def unpackCode (a : Fin 512) : BinaryThreeCode :=
  fun j => binaryThreeWord (a.val >>> (3 * j.val))

private def packCode (c : BinaryThreeCode) : ℕ :=
  ∑ j : Fin 3, 8 ^ j.val * ∑ k : Fin 3, if c j k = 1 then 2 ^ k.val else 0

private theorem unpackCode_injective : Function.Injective unpackCode := by
  have h : ∀ a : Fin 512, packCode (unpackCode a) = a.val := by decide +kernel
  intro a b he
  exact Fin.ext ((h a).symm.trans ((congrArg packCode he).trans (h b)))

private def targetKeys (i : Fin 6) : Finset (Fin 512) :=
  ((targetCertificate i).map Prod.fst).toFinset

private def targetOrbit (i : Fin 6) : Finset BinaryThreeCode :=
  (targetKeys i).image unpackCode

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem targetCertificate_sound : ∀ (i : Fin 6) (u : Fin 512 × Fin 512),
    u ∈ targetCertificate i →
    (∀ v : BinaryThreeVector, binaryThreeCodeMap (unpackCode u.1) v = 0 → v = 0) ∧
    (∀ v : BinaryThreeVector, binaryThreeCodeMap (unpackCode u.2) v = 0 → v = 0) ∧
    ∀ j : Fin 3, binaryThreeCodeMap (unpackCode u.1) (unpackCode u.2 j) =
      binaryThreeCodeMap (unpackCode u.2) (binaryThreeRepCode i j) := by
  intro i u hu
  have h (i : Fin 6) : (targetCertificate i).all (fun a =>
    decide ((∀ v : BinaryThreeVector, binaryThreeCodeMap (unpackCode a.1) v = 0 → v = 0) ∧
      (∀ v : BinaryThreeVector, binaryThreeCodeMap (unpackCode a.2) v = 0 → v = 0) ∧
      ∀ j : Fin 3, binaryThreeCodeMap (unpackCode a.1) (unpackCode a.2 j) =
        binaryThreeCodeMap (unpackCode a.2) (binaryThreeRepCode i j))) = true := by
    revert i
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h i) u hu)

private theorem card_targetOrbit (i : Fin 6) : (targetOrbit i).card = binaryThreeClassSize i := by
  rw [targetOrbit, card_image_of_injective _ unpackCode_injective]
  revert i
  decide +kernel

private theorem targetOrbit_disjoint (i j : Fin 6) (hij : i ≠ j) :
    Disjoint (targetOrbit i) (targetOrbit j) := by
  have h : ∀ i j : Fin 6, i ≠ j → Disjoint (targetKeys i) (targetKeys j) := by decide +kernel
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, he⟩ := mem_image.mp hy
  exact disjoint_left.mp (h i j hij) ha (unpackCode_injective he ▸ hb)

private theorem targetOrbit_witness (i : Fin 6) {c : BinaryThreeCode} (hc : c ∈ targetOrbit i) :
    ∃ h : c ∈ binaryThreeInvertibleCodes, ∃ A : AddAut BinaryThreeVector,
      binaryThreeDecode c h = A + binaryThreeRepresentative i - A := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hu' := targetCertificate_sound i u hu
  have ha : unpackCode u.1 ∈ binaryThreeInvertibleCodes := mem_filter.mpr ⟨mem_univ _, hu'.1⟩
  have hb : unpackCode u.2 ∈ binaryThreeInvertibleCodes := mem_filter.mpr ⟨mem_univ _, hu'.2.1⟩
  let A := binaryThreeDecode (unpackCode u.2) hb
  let R := binaryThreeRepresentative i
  have hcomm :
      (binaryThreeCodeMap (unpackCode u.1)).comp (binaryThreeCodeMap (unpackCode u.2)) =
        (binaryThreeCodeMap (unpackCode u.2)).comp (binaryThreeCodeMap (binaryThreeRepCode i)) := by
    apply (Pi.basisFun (ZMod 2) (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      binaryThreeCodeMap_single, binaryThreeCodeMap_single]
    exact hu'.2.2 j
  refine ⟨ha, A, AddEquiv.ext fun x => ?_⟩
  change binaryThreeDecode (unpackCode u.1) ha x = A (R (A.symm x))
  have h := DFunLike.congr_fun hcomm (A.symm x)
  change binaryThreeDecode (unpackCode u.1) ha (A (A.symm x)) = A (R (A.symm x)) at h
  rwa [A.apply_symm_apply] at h

private theorem targetOrbit_union : univ.biUnion targetOrbit = binaryThreeInvertibleCodes := by
  classical
  let : Finite (AddAut BinaryThreeVector) := finite_addAut 3
  let : Fintype (AddAut BinaryThreeVector) := Fintype.ofFinite _
  have hcodes : (univ : Finset (AddAut BinaryThreeVector)).image codeOf = binaryThreeInvertibleCodes := by
    ext c
    constructor
    · rintro hc
      obtain ⟨a, _, rfl⟩ := mem_image.mp hc
      exact codeOf_mem a
    · intro hc
      exact mem_image.mpr ⟨binaryThreeDecode c hc, mem_univ _, codeOf_decode c hc⟩
  have hc : binaryThreeInvertibleCodes.card = 168 := by
    rw [← hcodes, card_image_of_injective _ codeOf_injective, card_univ,
      ← Nat.card_eq_fintype_card, card_addAut_eq_glCard]
    decide +kernel
  have hdisj : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint targetOrbit :=
    fun i _ j _ hij => targetOrbit_disjoint i j hij
  apply eq_of_subset_of_card_le
  · intro c h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact (targetOrbit_witness i hi).choose
  · rw [card_biUnion hdisj, hc]
    simp only [card_targetOrbit]
    decide +kernel

/-- Bound a sum over binary target automorphisms using the six representative bounds. -/
theorem sum_binaryThreeAut_le_of_representatives [Fintype (AddAut BinaryThreeVector)]
    (f : AddAut BinaryThreeVector → ℕ) (bound : Fin 6 → ℕ)
    (hbound : ∀ i A, f (A + binaryThreeRepresentative i - A) ≤ bound i) :
    (∑ A, f A) ≤ ∑ i : Fin 6, binaryThreeClassSize i * bound i := by
  classical
  let F (c : BinaryThreeCode) := if hc : c ∈ binaryThreeInvertibleCodes then f (binaryThreeDecode c hc) else 0
  have himage : (univ : Finset (AddAut BinaryThreeVector)).image codeOf = binaryThreeInvertibleCodes := by
    ext c
    constructor
    · rintro hc
      obtain ⟨a, _, rfl⟩ := mem_image.mp hc
      exact codeOf_mem a
    · intro hc
      exact mem_image.mpr ⟨binaryThreeDecode c hc, mem_univ _, codeOf_decode c hc⟩
  have hsum : (∑ A, f A) = ∑ c ∈ binaryThreeInvertibleCodes, F c := by
    rw [← himage, sum_image (fun a _ b _ hab => codeOf_injective hab)]
    exact sum_congr rfl fun a _ => by
      simp only [F, dite_eq_left (codeOf_mem a), decode_codeOf]
  have hdisj : (↑(univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint targetOrbit :=
    fun i _ j _ hij => targetOrbit_disjoint i j hij
  rw [hsum, ← targetOrbit_union, sum_biUnion hdisj]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ _c ∈ targetOrbit i, bound i := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨hmem, A, he⟩ := targetOrbit_witness i hc
      change (if h : c ∈ binaryThreeInvertibleCodes then f (binaryThreeDecode c h) else 0) ≤ bound i
      rw [dite_eq_left hmem, he]
      exact hbound i A
    _ = binaryThreeClassSize i * bound i := by simp [card_targetOrbit]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sum_binaryThreeAut_le_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sum_binaryThreeAut_le_of_representatives
