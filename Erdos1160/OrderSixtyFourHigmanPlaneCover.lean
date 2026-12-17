module

public import Erdos1160.HigmanQuadraticAction
public import Erdos1160.HigmanCoefficientMap
public import Erdos1160.HigmanCount

import Mathlib.Tactic.FinCases

/-!
# A two-stage cover of binary quadratic pencils in four variables

First a change of variables puts one nonzero scalar form in its orbit
representative. A second change of variables, together with a change
of the two output coordinates, reaches a representative of the pencil.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Finset

abbrev PlaneMask := Fin 1024

abbrev PlaneVector := Fin 4 → ZMod 2
abbrev PlaneOutput := Fin 2 → ZMod 2

def planeBit (n i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0

/-- The upper-triangular coefficients are numbered in lexicographic order. -/
def planeIndex (p : Idx 4) : Fin 10 :=
  Fin.ofNat 10 ((![0, 3, 5, 6] : Fin 4 → ℕ) p.val.1 + p.val.2.val)

/-- Interpret a mask as a scalar coefficient family. -/
def planeScalar (m : PlaneMask) (p : Idx 4) : ZMod 2 :=
  planeBit m.val (planeIndex p).val

/-- Interpret a pair of masks as a binary coefficient family. -/
def planeCoefficients (m : PlaneMask × PlaneMask) (p : Idx 4) : PlaneOutput :=
  Fin.cases (planeScalar m.1 p) (fun _ => planeScalar m.2 p)

private theorem bit_injective {n : ℕ} {a b : Fin (2 ^ n)}
    (h : ∀ i : Fin n, planeBit a.val i.val = planeBit b.val i.val) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · have hh := h ⟨j, hj⟩
    unfold planeBit at hh
    cases h₁ : a.val.testBit j <;> cases h₂ : b.val.testBit j <;> simp_all
  · rw [Nat.testBit_lt_two_pow (a.isLt.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
      Nat.testBit_lt_two_pow (b.isLt.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]

private theorem point_injective {d : ℕ} :
    Function.Injective (fun m : Fin (2 ^ d) => fun i : Fin d => planeBit m.val i.val) :=
  fun _ _ h => bit_injective (congrFun h)

private theorem point_surjective (d : ℕ) :
    Function.Surjective (fun m : Fin (2 ^ d) => fun i : Fin d => planeBit m.val i.val) := by
  classical
  have hcard : Fintype.card (Fin (2 ^ d)) = Fintype.card (Fin d → ZMod 2) := by
    simp
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨point_injective, hcard⟩ |>.2

/-- The vector encoded by a four-planeBit input. -/
def planePoint (x : Fin 16) : PlaneVector := fun i => planeBit x.val i.val

theorem planePoint_surjective : Function.Surjective planePoint := point_surjective 4

private theorem planeIndex_surjective : Function.Surjective planeIndex := by
  decide +kernel

private theorem planeScalar_injective : Function.Injective planeScalar := by
  intro a b h
  apply bit_injective (n := 10)
  intro i
  obtain ⟨p, hp⟩ := planeIndex_surjective i
  subst i
  exact congrFun h p

private theorem planeScalar_surjective : Function.Surjective planeScalar := by
  classical
  have hcard : Fintype.card PlaneMask = Fintype.card (Idx 4 → ZMod 2) := by
    simp [card_idx]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨planeScalar_injective, hcard⟩ |>.2

private theorem planeCoefficients_surjective : Function.Surjective planeCoefficients := by
  intro b
  obtain ⟨a, ha⟩ := planeScalar_surjective (fun p => b p 0)
  obtain ⟨c, hc⟩ := planeScalar_surjective (fun p => b p 1)
  refine ⟨(a, c), ?_⟩
  funext p j
  fin_cases j
  · exact congrFun ha p
  · exact congrFun hc p

/-- Four source columns packed consecutively in four-planeBit fields. -/
def planeSource (m : ℕ) : PlaneVector →ₗ[ZMod 2] PlaneVector :=
  Fintype.linearCombination (ZMod 2) (fun i : Fin 4 => planePoint (Fin.ofNat 16 (m >>> (4 * i.val))))

/-- The six possible selections of two rows from a binary pencil. -/
def planeTarget (j : Fin 6) : PlaneOutput →ₗ[ZMod 2] PlaneOutput :=
  let cols : Fin 6 → Fin 2 → Fin 4 :=
    ![![1, 2], ![3, 2], ![2, 1], ![2, 3], ![3, 1], ![1, 3]]
  Fintype.linearCombination (ZMod 2) (fun i : Fin 2 => fun k : Fin 2 => planeBit (cols j i).val k.val)

/-- The packed matrix has zero kernel. -/
def planeSourceCheck (m : ℕ) : Prop :=
  ∀ x : Fin 16, x ≠ 0 → planeSource m (planePoint x) ≠ 0

instance (m : ℕ) : Decidable (planeSourceCheck m) := by
  unfold planeSourceCheck
  infer_instance

private theorem planeSource_bijective (m : ℕ) (hm : planeSourceCheck m) :
    Function.Bijective (planeSource m) := by
  have hi : Function.Injective (planeSource m) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨x, rfl⟩ := planePoint_surjective v
    have hx : x = 0 := by by_contra h; exact hm x h hv
    subst x
    funext i
    simp [planePoint, planeBit]
  exact ⟨hi, Finite.surjective_of_injective hi⟩

private theorem planeTarget_bijective (j : Fin 6) : Function.Bijective (planeTarget j) := by
  have hi : ∀ j : Fin 6, Function.Injective (planeTarget j) := by
    unfold Function.Injective
    decide +kernel
  exact ⟨hi j, Finite.surjective_of_injective (hi j)⟩

/-- Evaluate the scalar form with the given coefficient mask. -/
def planeScalarValue (m : PlaneMask) (v : PlaneVector) : ZMod 2 :=
  quad (planeCoefficients (m, 0)) v 0

private theorem planeValue_fst (m : PlaneMask × PlaneMask) (v : PlaneVector) :
    quad (planeCoefficients m) v 0 = planeScalarValue m.1 v := rfl

private theorem planeValue_snd (m : PlaneMask × PlaneMask) (v : PlaneVector) :
    quad (planeCoefficients m) v 1 = planeScalarValue m.2 v := rfl

private theorem planeScalarValue_injective : Function.Injective planeScalarValue := by
  intro a b h
  have hh : quad (planeCoefficients (a, 0)) = quad (planeCoefficients (b, 0)) := by
    funext v j
    fin_cases j
    · exact congrFun h v
    · exact (planeValue_snd _ _).trans (planeValue_snd _ _).symm
  have he := congrArg decode hh
  rw [decode_quad, decode_quad] at he
  exact planeScalar_injective (funext fun p => congrFun (congrFun he p) 0)

private theorem planeCoefficients_eligible (m : PlaneMask × PlaneMask)
    (hm : Spans (planeCoefficients m)) :
    m.1 ≠ 0 ∧ m.2 ≠ 0 ∧ m.1 ≠ m.2 := by
  have h := (coefficientLinearMap_surjective_iff _).mpr hm
  obtain ⟨x, hx⟩ := h (Pi.single 0 1)
  obtain ⟨y, hy⟩ := h (Pi.single 1 1)
  have hx0 := congrFun hx 0
  have hx1 := congrFun hx 1
  have hy1 := congrFun hy 1
  simp only [coefficientLinearMap, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    at hx0 hx1 hy1
  change ∑ p : Idx 4, x p * planeScalar m.1 p = 1 at hx0
  change ∑ p : Idx 4, x p * planeScalar m.2 p = 0 at hx1
  change ∑ p : Idx 4, y p * planeScalar m.2 p = 1 at hy1
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    simp [hz, planeScalar, planeBit] at hx0
  · intro hz
    simp [hz, planeScalar, planeBit] at hy1
  · intro hz
    rw [hz, hx1] at hx0
    contradiction

/-- Data that place a nonzero scalar form in a selected representative. -/
def planeFirstCheck {r : ℕ} (rep : Fin r → PlaneMask)
    (witness : PlaneMask → ℕ × Fin r) (q : PlaneMask) : Prop :=
  q ≠ 0 → let (m, j) := witness q
    planeSourceCheck m ∧ ∀ v : Fin 16,
      planeScalarValue q (planeSource m (planePoint v)) =
        planeScalarValue (rep j) (planePoint v)

instance {r : ℕ} (rep : Fin r → PlaneMask) (witness : PlaneMask → ℕ × Fin r) (q : PlaneMask) :
    Decidable (planeFirstCheck rep witness q) := by
  unfold planeFirstCheck
  infer_instance

/-- Data that take each eligible normalized pair to a selected representative. -/
def planeSecondCheck {r t : ℕ} (rep : Fin r → PlaneMask) (target : Fin t → PlaneMask × PlaneMask)
    (witness : Fin r → PlaneMask → ℕ × Fin t × Fin 6) (i : Fin r) (q : PlaneMask) : Prop :=
  rep i ≠ 0 → q ≠ 0 → rep i ≠ q → let (m, j, b) := witness i q
    planeSourceCheck m ∧ ∀ v : Fin 16,
      planeTarget b (quad (planeCoefficients (rep i, q)) (planeSource m (planePoint v))) =
        quad (planeCoefficients (target j)) (planePoint v)

instance {r t : ℕ} (rep : Fin r → PlaneMask) (target : Fin t → PlaneMask × PlaneMask)
    (witness : Fin r → PlaneMask → ℕ × Fin t × Fin 6) (i : Fin r) (q : PlaneMask) :
    Decidable (planeSecondCheck rep target witness i q) := by
  unfold planeSecondCheck
  infer_instance

open Classical in
/-- The scalar and pair certificates cover all four-by-two spanning classes. -/
theorem plane_classes_le_of_checks {r t : ℕ}
    (rep : Fin r → PlaneMask) (target : Fin t → PlaneMask × PlaneMask)
    (first : PlaneMask → ℕ × Fin r) (second : Fin r → PlaneMask → ℕ × Fin t × Fin 6)
    (hfirst : ∀ q, planeFirstCheck rep first q)
    (hsecond : ∀ i q, planeSecondCheck rep target second i q) :
    #((spanning 4 2).image (hclass 4 2)) ≤ t := by
  have hcover : (spanning 4 2).image (hclass 4 2) ⊆
      Finset.univ.image (fun j : Fin t => hclass 4 2 (planeCoefficients (target j))) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    have hb' : Spans b := by simpa [spanning] using hb
    obtain ⟨⟨q, c⟩, rfl⟩ := planeCoefficients_surjective b
    have hq := (planeCoefficients_eligible (q, c) hb').1
    obtain ⟨hmat, hscalar⟩ := hfirst q hq
    let A := LinearEquiv.ofBijective _ (planeSource_bijective _ hmat)
    let g : BinaryCoordinateChange 4 2 := Multiplicative.ofAdd (A.symm.toAddEquiv, AddEquiv.refl _)
    let p : SpanningFamily 4 2 := ⟨planeCoefficients (q, c), hb'⟩
    let z := g • p
    obtain ⟨⟨q', c'⟩, hpair⟩ := planeCoefficients_surjective z.val
    have hcanon : q' = rep (first q).2 := by
      apply planeScalarValue_injective
      funext v
      obtain ⟨u, rfl⟩ := planePoint_surjective v
      have h := congrFun (quad_smul g p (planePoint u)) 0
      change quad z.val (planePoint u) 0 = planeScalarValue q (planeSource (first q).1 (planePoint u)) at h
      rw [← hpair, planeValue_fst] at h
      exact h.trans (hscalar u)
    have hz : Spans (planeCoefficients (rep (first q).2, c')) := by
      simpa only [← hcanon, hpair] using z.property
    obtain ⟨hn, hn', hne⟩ := planeCoefficients_eligible _ hz
    let w := second (first q).2 c'
    have hcert := hsecond (first q).2 c' hn hn' hne
    obtain ⟨hmat', hplane⟩ := hcert
    let A' := LinearEquiv.ofBijective _ (planeSource_bijective _ hmat')
    let B := LinearEquiv.ofBijective _ (planeTarget_bijective w.2.2)
    let g' : BinaryCoordinateChange 4 2 := Multiplicative.ofAdd (A'.symm.toAddEquiv, B.toAddEquiv)
    have hrep : (g' • z).val = planeCoefficients (target w.2.1) := by
      rw [← decode_quad (g' • z).val, ← decode_quad (planeCoefficients (target w.2.1))]
      apply congrArg decode
      funext v
      obtain ⟨u, rfl⟩ := planePoint_surjective v
      rw [quad_smul]
      change planeTarget w.2.2 (quad z.val (planeSource w.1 (planePoint u))) = _
      rw [← hpair, hcanon]
      exact hplane u
    have e := (nonempty_mulEquiv_iff_exists_smul_eq p (g' • z)).mpr
      ⟨g' * g, mul_smul g' g p⟩
    rw [hrep] at e
    exact mem_image.mpr ⟨w.2.1, mem_univ _, (cls_eq_iff _ _).mpr e |>.symm⟩
  exact (card_le_card hcover).trans (card_image_le.trans_eq (by simp))

end Erdos1160.Higman
