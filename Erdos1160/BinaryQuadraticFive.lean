module

public import Erdos1160.HigmanQuadraticAction
public import Erdos1160.BinaryAlternatingBasis

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary quadratic forms in dimension five

An alternating basis reduces the polar form to zero, one, or two symplectic
pairs. For each of these three tables, the five squares determine the form.
The finite check supplies an invertible change of basis to one of eight forms.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

private abbrev V := Fin 5 → ZMod 2
private abbrev W := Fin 1 → ZMod 2

private def standardFamily (r : ℕ) (s : V) (p : Idx 5) : W :=
  fun _ => if p.1.1 = p.1.2 then s p.1.1 else binaryAlternatingEntry r p.1.1.val p.1.2.val

private def bit (n i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0

private def bits (n : ℕ) : V := fun i => bit n i.val

private def mask (s : V) : ℕ :=
  (s 0).val + 2 * (s 1).val + 4 * (s 2).val + 8 * (s 3).val + 16 * (s 4).val

private def canonicalRank (j : Fin 8) : Fin 3 :=
  (#[0, 0, 1, 1, 1, 2, 2, 2] : Array (Fin 3))[j.val]!

private def canonicalSquares (j : Fin 8) : ℕ :=
  (#[0, 1, 0, 3, 4, 0, 3, 16] : Array ℕ)[j.val]!

private def canonicalForm (j : Fin 8) : Idx 5 → W :=
  standardFamily (canonicalRank j).val (bits (canonicalSquares j))

-- Each entry contains the canonical form index and the change of basis and
-- its inverse. The matrices are packed as five columns of five bits.
private def squareNormalForms0 : Array (Nat × Nat × Nat) := #[
  (0, 17043521, 17043521), (1, 17043521, 17043521), (1, 17043491, 17043554),
  (1, 17043553, 17043553), (1, 17040453, 17044548), (1, 17044545, 17044545),
  (1, 17045539, 17046626), (1, 17044577, 17044577), (1, 16814153, 17076296),
  (1, 17076289, 17076289), (1, 17109027, 17141858), (1, 17076321, 17076321),
  (1, 17171525, 17208388), (1, 17077313, 17077313), (1, 17111075, 17144930),
  (1, 17077345, 17077345), (1, 1314897, 18092112), (1, 18092097, 18092097),
  (1, 19140643, 20189282), (1, 18092129, 18092129), (1, 21234757, 22287428),
  (1, 18093121, 18093121), (1, 19142691, 20192354), (1, 18093153, 18093153),
  (1, 25202761, 26513480), (1, 18124865, 18124865), (1, 19206179, 20287586),
  (1, 18124897, 18124897), (1, 21365829, 22451268), (1, 18125889, 18125889),
  (1, 19208227, 20290658), (1, 18125921, 18125921)
]

private def squareNormalForms1 : Array (Nat × Nat × Nat) := #[
  (2, 17043521, 17043521), (2, 17043523, 17043523), (2, 17043553, 17043553),
  (3, 17043521, 17043521), (4, 17043521, 17043521), (4, 17043525, 17043525),
  (4, 17043649, 17043649), (4, 17043653, 17043653), (4, 16920641, 17178689),
  (4, 16920653, 17178693), (4, 16921025, 17178817), (4, 16921037, 17178821),
  (4, 17174593, 17174593), (4, 17174597, 17174597), (4, 17174721, 17174721),
  (4, 17174725, 17174725), (4, 4476993, 21250113), (4, 4477013, 21250117),
  (4, 4477633, 21250241), (4, 4477653, 21250245), (4, 21237825, 21237825),
  (4, 21237829, 21237829), (4, 21237953, 21237953), (4, 21237957, 21237957),
  (4, 25309249, 29761601), (4, 25309261, 29761605), (4, 25309633, 29761729),
  (4, 25309645, 29761733), (4, 21368897, 21368897), (4, 21368901, 21368901),
  (4, 21369025, 21369025), (4, 21369029, 21369029)
]

private def squareNormalForms2 : Array (Nat × Nat × Nat) := #[
  (5, 17043521, 17043521), (5, 17043523, 17043523), (5, 17043553, 17043553),
  (6, 17043521, 17043521), (5, 17051713, 17051713), (5, 17053771, 17053771),
  (5, 17053025, 17053025), (6, 17051713, 17051713), (5, 17174593, 17174593),
  (5, 17240135, 17240135), (5, 17207521, 17207521), (6, 17174593, 17174593),
  (6, 17018286, 17018286), (6, 16950753, 16950753), (6, 16984143, 16984143),
  (5, 17018286, 17018286), (7, 17043521, 17043521), (7, 17043537, 17043537),
  (7, 17044033, 17044033), (7, 17044049, 17044049), (7, 17059905, 17059905),
  (7, 17053771, 17053771), (7, 17053025, 17053025), (7, 17069937, 17053041),
  (7, 17567809, 17567809), (7, 17240135, 17240135), (7, 17207521, 17207521),
  (7, 17732337, 17207537), (7, 17584193, 17584193), (7, 17780823, 17256519),
  (7, 17748705, 17223905), (7, 17018286, 17018286)
]

private def normalData (r : Fin 3) (s : ℕ) : ℕ × ℕ × ℕ :=
  (if r = 0 then squareNormalForms0 else if r = 1 then squareNormalForms1
    else squareNormalForms2)[s]!

private def normalIndex (r : Fin 3) (s : ℕ) : Fin 8 := Fin.ofNat 8 (normalData r s).1

private def packedLinearMap (n : ℕ) : V →ₗ[ZMod 2] V :=
  Matrix.mulVecLin (fun i j : Fin 5 => bit n (5 * j.val + i.val))

private def normalForward (r : Fin 3) (s : V) := packedLinearMap (normalData r (mask s)).2.1

private def normalInverse (r : Fin 3) (s : V) := packedLinearMap (normalData r (mask s)).2.2

private def packedColumn (matrix vector j : ℕ) : ℕ :=
  if vector.testBit j then matrix >>> (5 * j) else 0

private def packedApply (matrix vector : ℕ) : ℕ :=
  packedColumn matrix vector 0 ^^^ packedColumn matrix vector 1 ^^^ packedColumn matrix vector 2 ^^^
    packedColumn matrix vector 3 ^^^ packedColumn matrix vector 4

private theorem bit_xor (a b i : ℕ) : bit (a ^^^ b) i = bit a i + bit b i := by
  simp only [bit, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

private theorem bit_column (matrix vector i j : ℕ) :
    bit (packedColumn matrix vector j) i = bit matrix (5 * j + i) * bit vector j := by
  simp only [bit, packedColumn]
  by_cases h : vector.testBit j = true <;> simp [h, Nat.testBit_shiftRight]

private theorem bits_apply (matrix vector : ℕ) :
    bits (packedApply matrix vector) = packedLinearMap matrix (bits vector) := by
  funext i
  change bit (packedApply matrix vector) i.val =
    ∑ j : Fin 5, bit matrix (5 * j.val + i.val) * bit vector j.val
  simp only [packedApply, bit_xor, bit_column, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceMul, zero_add, add_zero, add_assoc]

private theorem bits_cover (s : V) : ∃ n : Fin 32, bits n.val = s := by
  have hlt : ∀ s : V, mask s < 32 := by decide +kernel
  have heq : ∀ s : V, bits (mask s) = s := by decide +kernel
  exact ⟨⟨mask s, hlt s⟩, heq s⟩

private theorem mask_bits : ∀ s : Fin 32, mask (bits s.val) = s.val := by
  decide +kernel

private theorem bits_two_pow : ∀ i : Fin 5, bits (2 ^ i.val) = Pi.single i 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem square_normal_form_inverse_check : ∀ (r : Fin 3) (s : Fin 32) (i : Fin 5),
    bits (packedApply (normalData r s.val).2.2 (packedApply (normalData r s.val).2.1 (2 ^ i.val))) =
      Pi.single i 1 := by
  decide +kernel

private theorem square_normal_form_inverse (r : Fin 3) (s v : V) :
    normalInverse r s (normalForward r s v) = v := by
  obtain ⟨s, rfl⟩ := bits_cover s
  have h : (normalInverse r (bits s.val)).comp (normalForward r (bits s.val)) = LinearMap.id := by
    apply (Pi.basisFun (ZMod 2) (Fin 5)).ext
    intro i
    simpa only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.id_apply, normalForward,
      normalInverse, mask_bits, bits_apply, bits_two_pow] using square_normal_form_inverse_check r s i
  exact LinearMap.congr_fun h v

private def scalarValue (r : ℕ) (s v : V) : ZMod 2 :=
  v 0 * v 0 * s 0 + v 1 * v 1 * s 1 + v 2 * v 2 * s 2 + v 3 * v 3 * s 3 + v 4 * v 4 * s 4 +
    (if 0 < r then v 0 * v 1 else 0) + (if 1 < r then v 2 * v 3 else 0)

private theorem standard_family_value (r : Fin 3) (s v : V) :
    quad (standardFamily r.val s) v 0 = scalarValue r.val s v := by
  have hidx : (Finset.univ : Finset (Idx 5)) =
    {⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
      ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(1, 1), by decide⟩,
      ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩,
      ⟨(2, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩,
      ⟨(3, 3), by decide⟩, ⟨(3, 4), by decide⟩, ⟨(4, 4), by decide⟩} := by decide +kernel
  unfold quad beta
  rw [hidx]
  fin_cases r <;> simp [standardFamily, binaryAlternatingEntry, scalarValue, Finset.sum_insert] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem square_normal_form_values_check : ∀ (r : Fin 3) (s v : Fin 32),
    scalarValue r.val (bits s.val) (bits (packedApply (normalData r s.val).2.1 v.val)) =
      scalarValue (canonicalRank (normalIndex r s.val)).val (bits (canonicalSquares (normalIndex r s.val)))
        (bits v.val) := by
  decide +kernel

private theorem square_normal_form_values (r : Fin 3) (s v : V) :
    quad (standardFamily r.val s) (normalForward r s v) 0 = quad (canonicalForm (normalIndex r (mask s))) v 0 := by
  obtain ⟨s, rfl⟩ := bits_cover s
  obtain ⟨v, rfl⟩ := bits_cover v
  simpa only [canonicalForm, standard_family_value, normalForward, mask_bits, bits_apply] using
    square_normal_form_values_check r s v

private noncomputable def normalChange (r : Fin 3) (s : V) : V ≃ₗ[ZMod 2] V :=
  LinearEquiv.ofBijective (normalForward r s)
    (Finite.injective_iff_bijective.mp fun v w h =>
      (square_normal_form_inverse r s v).symm.trans <|
        (congrArg (normalInverse r s) h).trans (square_normal_form_inverse r s w))

private theorem canonical_form_zero : canonicalForm 0 = 0 := by
  decide +kernel

private theorem exists_standard_family (b : Idx 5 → W) :
    ∃ (r : Fin 3) (s : V) (A : V ≃ₗ[ZMod 2] V),
      ∀ v, quad (standardFamily r.val s) v = quad b (A v) := by
  let Q := (betaBilin b).toQuadraticMap
  let P : QuadraticForm (ZMod 2) V := (LinearMap.proj (0 : Fin 1)).compQuadraticMap Q
  have hAlt : P.polarBilin.IsAlt := by
    intro x
    change QuadraticMap.polar P x x = 0
    rw [QuadraticMap.polar_self, two_nsmul, CharTwo.add_self_eq_zero]
  obtain ⟨r, hr, e, he⟩ := exists_binaryAlternatingBasis 5 (by simp [V]) P.polarBilin hAlt
  let A := (Pi.basisFun (ZMod 2) (Fin 5)).equiv e (Equiv.refl _)
  have hA (i : Fin 5) : A (Pi.single i 1) = e i := by
    simpa only [A, Pi.basisFun_apply, Equiv.refl_apply] using
      (Pi.basisFun (ZMod 2) (Fin 5)).equiv_apply e (Equiv.refl _) (i := i)
  let s : V := fun i => P (e i)
  have hs : decode (Q.comp A.toLinearMap) = standardFamily r s := by
    funext ⟨⟨i, j⟩, hij⟩ k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    by_cases h : i = j
    · subst j
      simp only [decode, standardFamily, ↓reduceIte, QuadraticMap.comp_apply,
        LinearEquiv.coe_coe, hA, s]
      rfl
    · simp only [decode, standardFamily, h, ↓reduceIte, Pi.sub_apply, QuadraticMap.comp_apply,
        LinearEquiv.coe_coe, map_add, hA]
      exact he i j
  refine ⟨⟨r, by omega⟩, s, A, fun v => ?_⟩
  change quad (standardFamily r s) v = _
  rw [← hs, quad_decode_quadratic]
  rfl

private theorem exists_nonzero_canonical_form (b : Idx 5 → W) (hb : Spans b) :
    ∃ j : Fin 8, j ≠ 0 ∧ Nonempty (HG (canonicalForm j) ≃* HG b) := by
  obtain ⟨r, s, A, hA⟩ := exists_standard_family b
  let C := (normalChange r s).trans A
  have hC (v : V) : quad (canonicalForm (normalIndex r (mask s))) v = quad b (C v) := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact (square_normal_form_values r s v).symm.trans (congrFun (hA (normalForward r s v)) 0)
  refine ⟨normalIndex r (mask s), ?_, nonempty_mulEquiv_of_quad_equiv C.toAddEquiv (AddEquiv.refl W) hC⟩
  intro hz
  have hzero (v : V) : quad (0 : Idx 5 → W) v = 0 := by
    funext k
    change (∑ p : Idx 5, v p.1.1 * v p.1.2 * 0) = 0
    simp only [mul_zero, sum_const_zero]
  have hbzero : quad b = quad (0 : Idx 5 → W) := by
    funext v
    obtain ⟨u, rfl⟩ := C.surjective v
    have h := hC u
    rw [hz, canonical_form_zero, hzero] at h
    exact h.symm.trans (hzero _).symm
  have hbzero' : b = 0 := by rw [← decode_quad b, hbzero, decode_quad]
  have hspan : Submodule.span (ZMod 2) (Set.range b) ≤ ⊥ := by
    rw [hbzero']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact Submodule.zero_mem _
  change Submodule.span (ZMod 2) (Set.range b) = ⊤ at hb
  rw [hb] at hspan
  exact top_ne_bot (hspan.antisymm bot_le)

/-- Seven quadratic forms cover all spanning Higman groups with five outer
coordinates and one central coordinate. -/
theorem exists_seven_rank_five_higman_models : ∃ b : Fin 7 → Idx 5 → Fin 1 → ZMod 2,
    ∀ c : Idx 5 → Fin 1 → ZMod 2, Spans c → ∃ i : Fin 7, Nonempty (HG (b i) ≃* HG c) := by
  refine ⟨fun i => canonicalForm i.succ, fun c hc => ?_⟩
  obtain ⟨j, hj, h⟩ := exists_nonzero_canonical_form c hc
  have hval : j.val ≠ 0 := fun h => hj (Fin.ext h)
  let i : Fin 7 := ⟨j.val - 1, by omega⟩
  have hi : i.succ = j := Fin.ext (by simp [i]; omega)
  refine ⟨i, ?_⟩
  change Nonempty (HG (canonicalForm i.succ) ≃* HG c)
  rw [hi]
  exact h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_seven_rank_five_higman_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_seven_rank_five_higman_models
