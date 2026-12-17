module

public import Erdos1160.OrderSixtyFourHigmanPlaneCover
public import Erdos1160.BinaryAssignment

import Mathlib.Tactic.FinCases

/-!
# Packed checking of quadratic pencil witnesses

Each scalar form has a truth table on sixteen inputs. The table for a
general form is the binary sum of the truth tables for its monomials.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Finset

private theorem planeBit_xor (a b j : ℕ) :
    planeBit (a ^^^ b) j = planeBit a j + planeBit b j := by
  unfold planeBit
  rw [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

private theorem planeBit_mod {a n j : ℕ} (hj : j < n) :
    planeBit (a % (2 ^ n)) j = planeBit a j := by
  simp [planeBit, Nat.testBit_mod_two_pow, hj]

private theorem planePoint_xor (a b : ℕ) :
    planePoint (Fin.ofNat 16 (a ^^^ b)) =
      planePoint (Fin.ofNat 16 a) + planePoint (Fin.ofNat 16 b) := by
  funext i
  change planeBit ((a ^^^ b) % 2 ^ 4) i.val =
    planeBit (a % 2 ^ 4) i.val + planeBit (b % 2 ^ 4) i.val
  rw [planeBit_mod i.isLt, planeBit_mod i.isLt, planeBit_mod i.isLt, planeBit_xor]

private theorem planePoint_zero : planePoint 0 = 0 := by
  funext i
  simp [planePoint, planeBit]

/-- The index of the transformed vector, calculated from four source columns. -/
def packedPlanePoint (m x : ℕ) : Fin 16 :=
  Fin.ofNat 16 (binaryAssignment 4 (fun j => (m >>> (4 * j)) % 16) x)

private theorem packedPlanePoint_eq (m : ℕ) (x : Fin 16) :
    planePoint (packedPlanePoint m x.val) = planeSource m (planePoint x) := by
  have h : ∀ z : ℕ, z < 2 ^ 4 →
      planePoint (packedPlanePoint m z) = planeSource m (planePoint (Fin.ofNat 16 z)) := by
    intro z hz
    refine binaryAssignment_induction (P := fun n =>
      planePoint (packedPlanePoint m n) = planeSource m (planePoint (Fin.ofNat 16 n))) 4 ?_ ?_ ?_ z hz
    · simp [packedPlanePoint, planePoint_zero]
    · intro a b ha hb
      unfold packedPlanePoint at ha hb ⊢
      rw [binaryAssignment_xor, planePoint_xor, planePoint_xor, ha, hb, map_add]
    · intro j hj
      have he : planePoint (Fin.ofNat 16 (2 ^ j)) = Pi.single ⟨j, hj⟩ 1 := by
        funext k
        change planeBit ((2 ^ j) % 2 ^ 4) k.val = (Pi.single ⟨j, hj⟩ 1 : PlaneVector) k
        rw [planeBit_mod k.isLt]
        by_cases h : k.val = j
        · have hk : k = ⟨j, hj⟩ := Fin.ext h
          simp [planeBit, hk]
        · have hk : k ≠ ⟨j, hj⟩ := fun h' => h (congrArg Fin.val h')
          unfold planeBit
          rw [Nat.testBit_two_pow_of_ne (Ne.symm h), Pi.single_eq_of_ne hk]
          rfl
      rw [he]
      simp [packedPlanePoint, binaryAssignment_two_pow 4 _ hj, planeSource]
      congr 1
      apply Fin.ext
      simp
  have he : Fin.ofNat 16 x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simpa only [he] using h x.val x.isLt

/-- A small truth table for the diagonal and mixed monomials. -/
def planeMonomialTable (j : ℕ) : ℕ :=
  (#[43690, 34952, 41120, 43520, 52428, 49344, 52224, 61680, 61440, 65280] : Array ℕ).getD j 0

/-- The truth table of a scalar form is the sum of its selected monomial tables. -/
def packedScalarTable (q : ℕ) : ℕ := binaryAssignment 10 planeMonomialTable q

private theorem planeScalarValue_sum (m : PlaneMask) (v : PlaneVector) :
    planeScalarValue m v =
      ∑ p : Idx 4, (v p.val.1 * v p.val.2) * planeScalar m p := by
  simp [planeScalarValue, quad, beta, planeCoefficients]

private theorem planeScalarValue_xor (a b : ℕ) (v : PlaneVector) :
    planeScalarValue (Fin.ofNat 1024 (a ^^^ b)) v =
      planeScalarValue (Fin.ofNat 1024 a) v + planeScalarValue (Fin.ofNat 1024 b) v := by
  simp only [planeScalarValue_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_add]
  congr 1
  change planeBit ((a ^^^ b) % 2 ^ 10) (planeIndex p).val =
    planeBit (a % 2 ^ 10) (planeIndex p).val + planeBit (b % 2 ^ 10) (planeIndex p).val
  rw [planeBit_mod (planeIndex p).isLt, planeBit_mod (planeIndex p).isLt,
    planeBit_mod (planeIndex p).isLt, planeBit_xor]

private theorem monomial_table_checked (j : Fin 10) (x : Fin 16) :
    planeBit (planeMonomialTable j.val) x.val =
      planeScalarValue (Fin.ofNat 1024 (2 ^ j.val)) (planePoint x) := by
  revert j x
  decide +kernel

private theorem packedScalarTable_eq (q : PlaneMask) (x : Fin 16) :
    planeBit (packedScalarTable q.val) x.val = planeScalarValue q (planePoint x) := by
  have h : ∀ n : ℕ, n < 2 ^ 10 →
      planeBit (packedScalarTable n) x.val =
        planeScalarValue (Fin.ofNat 1024 n) (planePoint x) := by
    intro n hn
    refine binaryAssignment_induction (P := fun z =>
      planeBit (packedScalarTable z) x.val =
        planeScalarValue (Fin.ofNat 1024 z) (planePoint x)) 10 ?_ ?_ ?_ n hn
    · simp [packedScalarTable, planeBit, planeScalarValue_sum, planeScalar]
    · intro a b ha hb
      unfold packedScalarTable at ha hb ⊢
      rw [binaryAssignment_xor, planeBit_xor, planeScalarValue_xor, ha, hb]
    · intro j hj
      rw [packedScalarTable, binaryAssignment_two_pow 10 _ hj]
      exact monomial_table_checked ⟨j, hj⟩ x
  have he : Fin.ofNat 1024 q.val = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  simpa only [he] using h q.val q.isLt

/-- Output coordinate selection on a pair of packed scalar values. -/
def packedPlaneTarget (j : Fin 6) (a b : Bool) : Bool × Bool :=
  (![ (a,b), (a,a ^^ b), (b,a), (b,a ^^ b), (a ^^ b,a), (a ^^ b,b)] : Fin 6 → Bool × Bool) j

private theorem packedPlaneTarget_eq (j : Fin 6) (a b : Bool) :
    let raw := packedPlaneTarget j a b
    planeTarget j (![if a then 1 else 0, if b then 1 else 0] : PlaneOutput) =
      ![if raw.1 then 1 else 0, if raw.2 then 1 else 0] := by
  revert j a b
  decide +kernel

private theorem planeSourceCheck_of_packed (m : ℕ)
    (hm : ∀ x : Fin 16, x ≠ 0 → packedPlanePoint m x.val ≠ 0) : planeSourceCheck m := by
  intro x hx hn
  apply hm x hx
  have hinj : Function.Injective planePoint := by
    unfold Function.Injective
    decide +kernel
  apply hinj
  rwa [packedPlanePoint_eq, planePoint_zero]

/-- Check the first certificate with packed source vectors and truth tables. -/
def packedPlaneFirstCheck {r : ℕ} (rep : Fin r → PlaneMask)
    (witness : PlaneMask → ℕ × Fin r) (q : PlaneMask) : Prop :=
  q ≠ 0 → let (m, j) := witness q
    (∀ x : Fin 16, x ≠ 0 → packedPlanePoint m x.val ≠ 0) ∧
    ∀ x : Fin 16, (packedScalarTable q.val).testBit (packedPlanePoint m x.val).val =
      (packedScalarTable (rep j).val).testBit x.val

instance {r : ℕ} (rep : Fin r → PlaneMask) (witness : PlaneMask → ℕ × Fin r) (q : PlaneMask) :
    Decidable (packedPlaneFirstCheck rep witness q) := by
  unfold packedPlaneFirstCheck
  infer_instance

theorem planeFirstCheck_of_packed {r : ℕ} {rep : Fin r → PlaneMask}
    {witness : PlaneMask → ℕ × Fin r} {q : PlaneMask}
    (h : packedPlaneFirstCheck rep witness q) : planeFirstCheck rep witness q := by
  intro hq
  obtain ⟨hm, htab⟩ := h hq
  refine ⟨planeSourceCheck_of_packed _ hm, fun x => ?_⟩
  apply Eq.trans (b := planeBit (packedScalarTable q.val) (packedPlanePoint (witness q).1 x.val).val)
  · rw [packedScalarTable_eq, packedPlanePoint_eq]
  · rw [← packedScalarTable_eq]
    unfold planeBit
    rw [htab]

/-- Check the second certificate with packed source vectors and truth tables. -/
def packedPlaneSecondCheck {r t : ℕ} (rep : Fin r → PlaneMask)
    (target : Fin t → PlaneMask × PlaneMask)
    (witness : Fin r → PlaneMask → ℕ × Fin t × Fin 6) (i : Fin r) (q : PlaneMask) : Prop :=
  rep i ≠ 0 → q ≠ 0 → rep i ≠ q → let (m, j, b) := witness i q
    (∀ x : Fin 16, x ≠ 0 → packedPlanePoint m x.val ≠ 0) ∧
    ∀ x : Fin 16,
      let p := packedPlanePoint m x.val
      packedPlaneTarget b ((packedScalarTable (rep i).val).testBit p.val)
        ((packedScalarTable q.val).testBit p.val) =
      ((packedScalarTable (target j).1.val).testBit x.val,
        (packedScalarTable (target j).2.val).testBit x.val)

instance {r t : ℕ} (rep : Fin r → PlaneMask) (target : Fin t → PlaneMask × PlaneMask)
    (witness : Fin r → PlaneMask → ℕ × Fin t × Fin 6) (i : Fin r) (q : PlaneMask) :
    Decidable (packedPlaneSecondCheck rep target witness i q) := by
  unfold packedPlaneSecondCheck
  infer_instance

private theorem quad_packedScalarTable (q r : PlaneMask) (x : Fin 16) :
    quad (planeCoefficients (q, r)) (planePoint x) =
      ![planeBit (packedScalarTable q.val) x.val, planeBit (packedScalarTable r.val) x.val] := by
  funext y
  fin_cases y
  · exact (packedScalarTable_eq q x).symm
  · exact (packedScalarTable_eq r x).symm

theorem planeSecondCheck_of_packed {r t : ℕ} {rep : Fin r → PlaneMask}
    {target : Fin t → PlaneMask × PlaneMask}
    {witness : Fin r → PlaneMask → ℕ × Fin t × Fin 6} {i : Fin r} {q : PlaneMask}
    (h : packedPlaneSecondCheck rep target witness i q) :
    planeSecondCheck rep target witness i q := by
  intro hi hq hneq
  obtain ⟨hm, htab⟩ := h hi hq hneq
  refine ⟨planeSourceCheck_of_packed _ hm, fun x => ?_⟩
  rw [← packedPlanePoint_eq, quad_packedScalarTable, quad_packedScalarTable]
  unfold planeBit
  rw [packedPlaneTarget_eq, htab]

end Erdos1160.Higman
