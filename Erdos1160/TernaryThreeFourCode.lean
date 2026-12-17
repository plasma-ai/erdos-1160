module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Four-group action charts in ternary dimension three

The code uses a cyclic coordinate of order eight and two binary coordinates.
The first binary coordinate acts on the cyclic coordinate by cubing. The
second is central. The charts identify fourth roots up to conjugation and
commuting pairs of involutions up to conjugation and change of basis.
-/

@[expose] public section

namespace Erdos1160

/-- Coordinates for the chosen Sylow two subgroup in ternary dimension three. -/
abbrev TernaryThreeFourCode := (Fin 8 × Bool) × Bool

def ternaryThreeFourOne : TernaryThreeFourCode := ((0, false), false)

def ternaryThreeFourMul (p q : TernaryThreeFourCode) : TernaryThreeFourCode :=
  ((Fin.ofNat 8 (p.1.1.val + (if p.1.2 then 3 else 1) * q.1.1.val),
    xor p.1.2 q.1.2), xor p.2 q.2)

def ternaryThreeFourInv (p : TernaryThreeFourCode) : TernaryThreeFourCode :=
  ((Fin.ofNat 8 (7 * (if p.1.2 then 3 else 1) * p.1.1.val), p.1.2), p.2)

def ternaryThreeFourConj (s p : TernaryThreeFourCode) : TernaryThreeFourCode :=
  ternaryThreeFourMul (ternaryThreeFourMul s p) (ternaryThreeFourInv s)

def ternaryThreeCyclicRepresentative : Fin 10 → TernaryThreeFourCode :=
  ![((0, false), false), ((0, false), true), ((0, true), false),
    ((0, true), true), ((1, true), false), ((1, true), true),
    ((2, false), false), ((2, false), true), ((4, false), false),
    ((4, false), true)]

def ternaryThreeKleinRepresentative : Fin 11 → TernaryThreeFourCode × TernaryThreeFourCode :=
  ![(((0, false), false), ((0, false), false)), (((0, false), false), ((0, false), true)),
    (((0, false), false), ((0, true), false)), (((0, false), false), ((0, true), true)),
    (((0, false), false), ((4, false), false)), (((0, false), false), ((4, false), true)),
    (((0, false), true), ((0, true), false)), (((0, false), true), ((4, false), false)),
    (((0, true), false), ((4, false), false)), (((0, true), false), ((4, false), true)),
    (((0, true), true), ((4, false), false))]

/-- The first two representative images and their product. -/
def ternaryThreeKleinGenerator (r : Fin 11) : Fin 3 → TernaryThreeFourCode :=
  let p := ternaryThreeKleinRepresentative r
  ![p.1, p.2, ternaryThreeFourMul p.1 p.2]

theorem ternaryThreeCyclicRepresentative_valid (r : Fin 10) :
    let p := ternaryThreeCyclicRepresentative r
    ternaryThreeFourMul (ternaryThreeFourMul p p) (ternaryThreeFourMul p p) =
      ternaryThreeFourOne := by
  decide +revert +kernel

theorem ternaryThreeKleinRepresentative_valid (r : Fin 11) :
    let p := (ternaryThreeKleinRepresentative r).1
    let q := (ternaryThreeKleinRepresentative r).2
    ternaryThreeFourMul p p = ternaryThreeFourOne ∧
      ternaryThreeFourMul q q = ternaryThreeFourOne ∧
        ternaryThreeFourMul p q = ternaryThreeFourMul q p := by
  decide +revert +kernel

set_option maxRecDepth 10000 in
private theorem ternaryThreeCyclicCertificate :
    ∀ p : TernaryThreeFourCode,
      ternaryThreeFourMul (ternaryThreeFourMul p p) (ternaryThreeFourMul p p) =
        ternaryThreeFourOne →
      ∃ (r : Fin 10) (s : TernaryThreeFourCode),
        ternaryThreeFourConj s (ternaryThreeCyclicRepresentative r) = p := by
  decide +kernel

/-- Every fourth root has one of ten representatives up to conjugation. -/
theorem ternaryThreeCyclicCoverage (p : TernaryThreeFourCode)
    (hp : ternaryThreeFourMul (ternaryThreeFourMul p p) (ternaryThreeFourMul p p) =
      ternaryThreeFourOne) :
    ∃ (r : Fin 10) (s : TernaryThreeFourCode),
      ternaryThreeFourConj s (ternaryThreeCyclicRepresentative r) = p :=
  ternaryThreeCyclicCertificate p hp

private def involutionCodes : Array TernaryThreeFourCode :=
  #[((0, false), false), ((0, false), true), ((0, true), false),
    ((0, true), true), ((2, true), false), ((2, true), true),
    ((4, false), false), ((4, false), true), ((4, true), false),
    ((4, true), true), ((6, true), false), ((6, true), true)]

private def involutionIndex (p : TernaryThreeFourCode) : ℕ :=
  (involutionCodes.findIdx? (· == p)).getD 0

-- The rows and columns follow involutionCodes. Each entry records a
-- representative index, a conjugator code, and two distinct basis indices.
private def kleinWitnessCodes : Array ℕ :=
  #[1, 289, 577, 865, 685, 973, 1153, 1441, 649, 937, 613, 901,
    291, 293, 1729, 1730, 1837, 1838, 2017, 2018, 1801, 1802, 1765, 1766,
    579, 1731, 581, 1733, 0, 0, 2305, 2593, 2306, 2594, 0, 0,
    867, 1734, 1735, 869, 0, 0, 2881, 2671, 2670, 2882, 0, 0,
    687, 1839, 0, 0, 689, 1841, 2347, 2701, 0, 0, 2346, 2702,
    975, 1842, 0, 0, 1843, 977, 2923, 2635, 0, 0, 2634, 2922,
    1155, 2019, 2307, 2883, 2345, 2921, 1157, 2021, 2309, 2885, 2343, 2919,
    1443, 2022, 2595, 2669, 2703, 2633, 2023, 1445, 2667, 2597, 2631, 2705,
    651, 1803, 2310, 2666, 0, 0, 2311, 2665, 653, 1805, 0, 0,
    939, 1806, 2598, 2886, 0, 0, 2887, 2599, 1807, 941, 0, 0,
    615, 1767, 0, 0, 2342, 2630, 2341, 2629, 0, 0, 617, 1769,
    903, 1770, 0, 0, 2706, 2918, 2917, 2707, 0, 0, 1771, 905]

private def codeOfIndex (k : ℕ) : TernaryThreeFourCode :=
  ((Fin.ofNat 8 (k / 4), decide (k / 2 % 2 = 1)), decide (k % 2 = 1))

private def kleinWitness (p q : TernaryThreeFourCode) :
    Fin 11 × TernaryThreeFourCode × Fin 3 × Fin 3 :=
  let code := kleinWitnessCodes[12 * involutionIndex p + involutionIndex q]?.getD 0
  (Fin.ofNat 11 (code / 288), codeOfIndex (code / 9 % 32),
    Fin.ofNat 3 (code / 3), Fin.ofNat 3 code)

private def kleinWitnessChecks (p q : TernaryThreeFourCode) : Prop :=
  let w := kleinWitness p q
  w.2.2.1 ≠ w.2.2.2 ∧
    ternaryThreeFourConj w.2.1 (ternaryThreeKleinGenerator w.1 w.2.2.1) = p ∧
      ternaryThreeFourConj w.2.1 (ternaryThreeKleinGenerator w.1 w.2.2.2) = q

private instance (p q : TernaryThreeFourCode) : Decidable (kleinWitnessChecks p q) := by
  unfold kleinWitnessChecks
  infer_instance

set_option maxRecDepth 10000 in
private theorem ternaryThreeKleinCertificate :
    ∀ p q : TernaryThreeFourCode,
      ternaryThreeFourMul p p = ternaryThreeFourOne →
      ternaryThreeFourMul q q = ternaryThreeFourOne →
      ternaryThreeFourMul p q = ternaryThreeFourMul q p →
      kleinWitnessChecks p q := by
  decide +kernel

/-- Every commuting pair of involutions has one of eleven representatives
up to conjugation and change of basis. -/
theorem ternaryThreeKleinCoverage (p q : TernaryThreeFourCode)
    (hp : ternaryThreeFourMul p p = ternaryThreeFourOne)
    (hq : ternaryThreeFourMul q q = ternaryThreeFourOne)
    (hcomm : ternaryThreeFourMul p q = ternaryThreeFourMul q p) :
    ∃ (r : Fin 11) (s : TernaryThreeFourCode) (i j : Fin 3),
      i ≠ j ∧ ternaryThreeFourConj s (ternaryThreeKleinGenerator r i) = p ∧
        ternaryThreeFourConj s (ternaryThreeKleinGenerator r j) = q := by
  let w := kleinWitness p q
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, ternaryThreeKleinCertificate p q hp hq hcomm⟩

end Erdos1160
