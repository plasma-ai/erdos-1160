module

public import Erdos1160.BinaryPermutationBoolCheck
public import Erdos1160.AdaptiveProfiledDyadicWitness
public import Erdos1160.BinaryPermutationFingerprintCount

import all Erdos1160.BinaryPermutationBoolCheck

/-!
# Packed order-128 witnesses

Each row contains permutation generators, square and conjugacy data,
and local profiles. One Boolean check verifies the row, and the generic
soundness theorem produces its adaptive witness.
-/

@[expose] public section

open Finset Erdos1160.BinaryPermutationChart

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos1160

/-- The data for an order-128 group witness before checking. -/
structure PackedOrder128ProfileWitness where
  chart : BinaryPermutationChart 7
  squareTable : ℕ
  squareWords : Point 7 → List (Point 7)
  involutions : List (Point 7)
  squareImage : List (Point 7)
  representativeCode : ℕ
  conjugatorCode : ℕ
  representatives : List (Point 7)
  expectedProfile : Point 7 → SmallGroupElementProfile
  obstructionRoot : Point 7
  obstructionTest : Point 7
  reducedFingerprint : ℕ
  fullFingerprint : ℕ

namespace PackedOrder128ProfileWitness

variable (d : PackedOrder128ProfileWitness)

def mul (x y : Point 7) : Point 7 := d.chart.wordPoint (Fin.val x) 7 y
def representative (x : Point 7) : Point 7 := entry 7 d.representativeCode x
def conjugator (x : Point 7) : Point 7 := entry 7 d.conjugatorCode x

def productOfSquares (d : PackedOrder128ProfileWitness) : List (Point 7) → Point 7
  | [] => origin 7
  | x :: xs => d.mul (d.mul x x) (productOfSquares d xs)

/-- The profile obtained from the raw data and packed multiplication. -/
def profile (x : Point 7) : SmallGroupElementProfile where
  order := 2 ^ squareOrderExponent d.squareTable 7 x
  squareRoots := squareRootCount d.squareTable x
  central := decide (∀ j : Fin 7,
    d.mul x (entry 7 (d.chart.generator j) (origin 7)) =
    d.mul (entry 7 (d.chart.generator j) (origin 7)) x)
  commutingInvolutions := (d.involutions.toFinset.filter fun y => d.mul x y = d.mul y x).card
  commutingSquares := (d.squareImage.toFinset.filter fun y => d.mul x y = d.mul y x).card

def expectedFingerprint (full : Bool) : ℕ :=
  smallGroupProfileFingerprint full
    ((univ : Finset (Point 7)).val.map (d.expectedProfile ∘ d.representative))

def generatorCommutes (x : Point 7) : Bool :=
  (List.finRange 7).all fun j =>
    let y := entry 7 (d.chart.generator j) (origin 7)
    Fin.val (d.mul x y) == Fin.val (d.mul y x)

def squareWordChecks : Bool :=
  allPoints 7 fun x => !((Fin.val (d.mul x x) == 0) && d.generatorCommutes x) ||
    (Fin.val (d.productOfSquares (d.squareWords x)) == Fin.val x)

def profileChecks (full : Bool) : Bool :=
  d.representatives.all fun x =>
    (d.profile x).fingerprintValue full == (d.expectedProfile x).fingerprintValue full

def obstructionCheck : Bool :=
  let s := d.mul d.obstructionRoot d.obstructionRoot
  !((Fin.val (d.mul s s) == 0) &&
    (Fin.val (d.mul s d.obstructionTest) == Fin.val (d.mul d.obstructionTest s)))

/-- The check is independent of all proof fields. -/
def check (refine : ℕ → Bool) : Bool :=
  d.chart.inversesBool && d.chart.squaresBool && d.chart.commutatorsBool && d.chart.orbitBool &&
  allPoints 7 (fun x => Fin.val (entry 7 d.squareTable x) == Fin.val (d.mul x x)) &&
  d.squareWordChecks &&
  decide (d.involutions.toFinset = involutionPoints 7 d.squareTable) &&
  decide (d.squareImage.toFinset = squareImagePoints 7 d.squareTable) &&
  allPoints 7 (fun x => Fin.val (d.mul (d.conjugator x) (d.representative x)) ==
    Fin.val (d.mul x (d.conjugator x))) &&
  allPoints 7 (fun x => decide (d.representative x ∈ d.representatives)) &&
  d.profileChecks false && (d.expectedFingerprint false == d.reducedFingerprint) &&
  (!refine d.reducedFingerprint ||
    (d.profileChecks true && (d.expectedFingerprint true == d.fullFingerprint))) &&
  d.obstructionCheck

theorem mul_eq (h : d.chart.InversesChecked) (x y : Point 7) :
    d.mul x y = d.chart.mulPoint h x y :=
  wordPoint_eq d.chart h (Fin.val x) 7 y

theorem allPoints_apply {f : Point 7 → Bool} (h : allPoints 7 f = true) (x : Point 7) :
    f x = true := List.all_eq_true.mp h x (List.mem_finRange x)

private theorem productOfSquares_eq (h : d.chart.InversesChecked) (xs : List (Point 7)) :
    d.productOfSquares xs = d.chart.squareProduct h xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [productOfSquares, squareProduct, d.mul_eq h, ih]

theorem profile_eq (h : d.chart.InversesChecked) (x : Point 7) :
    d.profile x = d.chart.computeProfile h d.squareTable d.involutions.toFinset d.squareImage.toFinset x := by
  simp only [profile, computeProfile, d.mul_eq h, generatorPoint, gen]
  rfl

theorem squareWords_of_check (h : d.chart.InversesChecked)
    (hc : d.squareWordChecks = true) : d.chart.SquareProductsChecked h d.squareWords := by
  intro x hsq hcomm
  have hgen : d.generatorCommutes x = true := by
    simp only [generatorCommutes, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
      d.mul_eq h]
    exact fun j => congrArg Fin.val (hcomm j)
  have hx := allPoints_apply hc x
  simp only [hgen, d.mul_eq h, hsq, Bool.and_true, origin, beq_self_eq_true,
    Bool.not_true, Bool.false_or, beq_iff_eq, d.productOfSquares_eq h] at hx
  exact Fin.ext hx

theorem obstruction_of_check (h : d.chart.InversesChecked)
    (hc : d.obstructionCheck = true) :
    d.chart.SquareObstructionChecked h d.obstructionRoot d.obstructionTest := by
  let s := d.mul d.obstructionRoot d.obstructionRoot
  change !((Fin.val (d.mul s s) == 0) &&
    (Fin.val (d.mul s d.obstructionTest) == Fin.val (d.mul d.obstructionTest s))) = true at hc
  have hfalse := Bool.eq_false_of_not_eq_true' hc
  rcases Bool.and_eq_false_iff.mp hfalse with hw | hw
  · refine Or.inl fun he => (beq_eq_false_iff_ne.mp hw) ?_
    simpa only [s, d.mul_eq h, origin] using congrArg Fin.val he
  · refine Or.inr fun he => (beq_eq_false_iff_ne.mp hw) ?_
    simpa only [s, d.mul_eq h] using congrArg Fin.val he

/-- Soundness of the packed row check. -/
def witness (refine : ℕ → Bool) (checked : d.check refine = true) : AdaptiveProfileWitness 7 refine := by
  simp only [check, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨i, s, c, o, diag, sw, inh, shq, conj, reps, lo, lokey, hi, outside⟩ := checked
  let inv := d.chart.inverses_of_bool i
  let sq := d.chart.squares_of_bool inv s
  let comm := d.chart.commutators_of_bool inv c
  let orbit := d.chart.orbit_of_bool inv o
  have hd : d.chart.DiagonalChecked inv d.squareTable := by
    intro x
    exact Fin.ext (by simpa only [beq_iff_eq, d.mul_eq inv] using allPoints_apply diag x)
  have hin : d.involutions.toFinset = involutionPoints 7 d.squareTable := of_decide_eq_true inh
  have him : d.squareImage.toFinset = squareImagePoints 7 d.squareTable := of_decide_eq_true shq
  have hconj (x : Point 7) : d.chart.mulPoint inv (d.conjugator x) (d.representative x) =
      d.chart.mulPoint inv x (d.conjugator x) :=
    Fin.ext (by simpa only [d.mul_eq inv, beq_iff_eq] using allPoints_apply conj x)
  have hrep (x : Point 7) : d.representative x ∈ d.representatives :=
    of_decide_eq_true (allPoints_apply reps x)
  have hf (full : Bool) (hf : d.profileChecks full = true) :
      finiteGroupFingerprint full (d.chart.finiteGroup inv sq comm orbit) = d.expectedFingerprint full := by
    calc
      _ = smallGroupProfileFingerprint full
          (@smallGroupProfile (Point 7) (d.chart.group inv sq comm orbit) inferInstance) :=
        @finiteGroupFingerprint_eq_of_fintype full (d.chart.finiteGroup inv sq comm orbit)
          (inferInstanceAs (Fintype (Point 7)))
      _ = smallGroupProfileFingerprint full
          ((univ : Finset (Point 7)).val.map (fun x =>
            d.chart.computeProfile inv d.squareTable d.involutions.toFinset d.squareImage.toFinset
              (d.representative x))) :=
        congrArg (smallGroupProfileFingerprint full)
          (d.chart.groupProfile_eq_computed inv sq comm orbit d.squareTable hd
            d.involutions.toFinset d.squareImage.toFinset hin him d.representative d.conjugator hconj)
      _ = _ := by
        apply map_profile_summary_eq
          (fun values : Multiset ℕ => values.sum % 2305843009213693951)
          (SmallGroupElementProfile.fingerprintValue full)
        intro x _
        have hx := List.all_eq_true.mp hf (d.representative x) (hrep x)
        simpa only [d.profile_eq inv, beq_iff_eq, Function.comp_apply] using hx
  refine
    { reduced :=
        { model := d.chart.finiteGroup inv sq comm orbit
          card_model := d.chart.card_finiteGroup inv sq comm orbit
          fingerprint := d.reducedFingerprint
          fingerprint_eq := (hf false lo).trans (beq_iff_eq.mp lokey)
          undoubled := fun H => d.chart.no_double_of_square_products inv sq comm orbit d.squareWords
            (d.squareWords_of_check inv sw) (G := H)
          excluded := fun H e => d.chart.of_square_obstruction inv sq comm orbit d.obstructionRoot
            d.obstructionTest (d.obstruction_of_check inv outside) (H := H) e.some }
      fullFingerprint := d.fullFingerprint
      fullFingerprint_eq := ?_ }
  intro hr
  have hhi : d.profileChecks true = true ∧ d.expectedFingerprint true = d.fullFingerprint := by
    simpa only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] using hi
  exact (hf true hhi.1).trans hhi.2

end PackedOrder128ProfileWitness
end Erdos1160

/-- info: 'Erdos1160.PackedOrder128ProfileWitness.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PackedOrder128ProfileWitness.witness
