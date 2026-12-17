module

public import Erdos1160.HigmanCentralThirdLayerSixteenActionCount
public import Erdos1160.HigmanJacobiFixedExteriorCoefficients
public import Erdos1160.BinaryAlternatingBasis

import all Erdos1160.HigmanCentralThirdLayerSixteenActionCount
import all Erdos1160.HigmanJacobiExteriorColumn

/-!
# Central third-layer charts with a fixed alternating tail
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The first scalar is diagonal, the remaining actions satisfy `P`, and
one exterior column is prescribed on the selected upper relators. -/
def FixedExteriorRelators {d k r t : ℕ} (hk : r ≤ k)
    (P : (Fin t → Fin d → Fin k → ZMod 2) → Prop) {I : Type*} (p : I ↪ Idx d) (j : Fin k)
    (b : I → ZMod 2) (c : CentralThirdLayerRelatorData d k (t + 1)) : Prop :=
  DiagonalFirstScalarRelators hk c ∧ P (fun l i j => c.action i j l.succ) ∧
    ∀ i, (c.coeff (p i)).1 j = b i

/-- Groups represented by a chart with the selected coefficients prescribed. -/
def HasFixedExteriorChart {k r t : ℕ} (d : ℕ) (hk : r ≤ k)
    (P : (Fin t → Fin d → Fin k → ZMod 2) → Prop) {I : Type*} (p : I ↪ Idx d) (j : Fin k)
    (b : I → ZMod 2) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k (t + 1),
    FixedExteriorRelators hk P p j b c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev FixedExteriorCoefficientFiber {d k r : ℕ} (hk : r ≤ k)
    {I : Type*} (p : I ↪ Idx d) (j : Fin k) (b : I → ZMod 2) :=
  {x : (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker // ∀ i, x.val (p i) j = b i}

/-- The action-table bound, diagonal Jacobi saving, and exterior coefficients
are counted together with the free bottom and square coordinates. -/
theorem gWith_fixedExteriorChart_le {d k r t a : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (P : (Fin t → Fin d → Fin k → ZMod 2) → Prop) (hcount : Nat.card {A // P A} ≤ 2 ^ a)
    {I : Type*} [Finite I] (p : I ↪ Idx d) (j : Fin k) (hj : r ≤ j.val) (b : I → ZMod 2) :
    gWith (HasFixedExteriorChart d hk P p j b) (2 ^ ((t + 1 + k) + d)) ≤
      2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + a - (d.choose 3 - (d - r).choose 3) - Nat.card I) := by
  let X := {c : CentralThirdLayerRelatorData d k (t + 1) // FixedExteriorRelators hk P p j b c}
  let C := {A // P A} × FixedExteriorCoefficientFiber hk p j b ×
    (Idx d → Fin (t + 1) → ZMod 2) × (Fin k → Fin (t + 1) → ZMod 2)
  let e (c : X) : C :=
    (⟨fun l i j => c.val.action i j l.succ, c.property.2.1⟩,
      ⟨⟨fun p => (c.val.coeff p).1, c.property.1.2⟩, c.property.2.2⟩,
      (fun p => (c.val.coeff p).2), c.val.lowerSquare)
  have he : Function.Injective e := by
    intro c c' h
    apply Subtype.ext
    have hfst := congrArg (fun q : C => q.2.1.val.val) h
    have hsnd := congrArg (fun q : C => q.2.2.1) h
    have hlow := congrArg (fun q : C => q.2.2.2) h
    have hfree := congrArg (fun q : C => q.1.val) h
    have hc : c.val.coeff = c'.val.coeff := funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : c.val.action = c'.val.action := by
      funext i j l
      refine Fin.cases ?_ (fun a => ?_) l
      · exact (c.property.1.1 i j).trans (c'.property.1.1 i j).symm
      · exact congrArg (fun A : Fin t → Fin d → Fin k → ZMod 2 => A a i j) hfree
    cases c with
    | mk c hc' =>
      cases c' with
      | mk c' hc'' =>
        cases c
        cases c'
        simp only at hc hlow ha
        cases hc
        cases hlow
        cases ha
        rfl
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - r).choose 3
  let N := Nat.card I
  have hS : S ≤ r * D := by
    have hc := finrank_ker_diagonalJacobi_add_choose hd (le_rfl : r ≤ r)
    change _ + S = r * D at hc
    omega
  have hN : N ≤ D := by
    have h := Nat.card_le_card_of_injective p p.injective
    rwa [Nat.card_eq_fintype_card (α := Idx d), card_idx] at h
  have hfit : S + N ≤ k * D := by
    calc
      _ ≤ r * D + D := Nat.add_le_add hS hN
      _ = (r + 1) * D := by rw [Nat.add_mul, one_mul]
      _ ≤ _ := Nat.mul_le_mul_right D (hj.trans_lt j.isLt)
  calc
    _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (FixedExteriorRelators hk P p j b)
    _ ≤ Nat.card C := Nat.card_le_card_of_injective e he
    _ = Nat.card {A // P A} * (2 ^ (k * D - S - N) * ((2 ^ (t + 1)) ^ D * (2 ^ (t + 1)) ^ k)) := by
      simp only [C, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, D, S, N,
        show Nat.card (FixedExteriorCoefficientFiber hk p j b) = _ from
          card_diagonalJacobi_fixedExteriorCoefficients hd hk p j hj b]
    _ ≤ 2 ^ a * (2 ^ (k * D - S - N) * ((2 ^ (t + 1)) ^ D * (2 ^ (t + 1)) ^ k)) := Nat.mul_le_mul_right _ hcount
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      change a + (k * D - S - N + ((t + 1) * D + (t + 1) * k)) = (k + (t + 1)) * D + (t + 1) * k + a - S - N
      rw [Nat.add_mul k (t + 1) D]
      omega

/-- The fixed exterior relators for a central layer of order sixteen. -/
def SixteenFixedExteriorRelators {d k r : ℕ} (hk : r ≤ k)
    (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop) {I : Type*} (p : I ↪ Idx d) (j : Fin k)
    (b : I → ZMod 2) (c : CentralThirdLayerRelatorData d k 4) : Prop :=
  FixedExteriorRelators (t := 3) hk P p j b c

/-- The fixed exterior chart for a central layer of order sixteen. -/
def HasSixteenFixedExteriorChart {k r : ℕ} (d : ℕ) (hk : r ≤ k)
    (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop) {I : Type*} (p : I ↪ Idx d) (j : Fin k)
    (b : I → ZMod 2) (G : FiniteGrp.{0}) : Prop :=
  HasFixedExteriorChart (t := 3) d hk P p j b G

/-- The fixed exterior coefficient bound for a central layer of order sixteen. -/
theorem gWith_sixteenFixedExteriorChart_le {d k r a : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop) (hcount : Nat.card {A // P A} ≤ 2 ^ a)
    {I : Type*} [Finite I] (p : I ↪ Idx d) (j : Fin k) (hj : r ≤ j.val) (b : I → ZMod 2) :
    gWith (HasSixteenFixedExteriorChart d hk P p j b) (2 ^ ((4 + k) + d)) ≤
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + a - (d.choose 3 - (d - r).choose 3) - Nat.card I) :=
  gWith_fixedExteriorChart_le hd hk P hcount p j hj b

/-- The strict pairs of upper indices after the first `a` coordinates. -/
abbrev SixteenTailPair (d a : ℕ) := {p : Fin (d - a) × Fin (d - a) // p.1 < p.2}

/-- View a strict pair in the tail as an upper relator index. -/
def sixteenTailPairEmbedding {d a : ℕ} (ha : a ≤ d) : SixteenTailPair d a ↪ Idx d :=
  let tail (i : Fin (d - a)) := Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a i)
  { toFun := fun p => ⟨(tail p.val.1, tail p.val.2), by
      change a + p.val.1.val ≤ a + p.val.2.val
      exact Nat.add_le_add_left p.property.le _⟩
    inj' := fun p q h => by
      have h1 := congrArg (fun q : Idx d => q.val.1.val) h
      have h2 := congrArg (fun q : Idx d => q.val.2.val) h
      change a + p.val.1.val = a + q.val.1.val at h1
      change a + p.val.2.val = a + q.val.2.val at h2
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) }

/-- The additional scalar actions use the fixed head, and the third lower
column has a canonical alternating table on the tail. -/
def HasSupportedTailChart {k : ℕ} (d t : ℕ) (hk : 3 ≤ k) (u : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasFixedExteriorChart d (by omega : 2 ≤ k)
    (fun (A : Fin t → Fin d → Fin k → ZMod 2) => ∀ l, HasBinaryArraySupport (min ((t + 1) * 2) d) 2 (A l))
    (sixteenTailPairEmbedding (min_le_right ((t + 1) * 2) d)) ⟨2, hk⟩
    (fun p => binaryAlternatingEntry u p.val.1.val p.val.2.val) G

/-- One fixed alternating table saves one bit per strict tail pair. -/
theorem gWith_supportedTailChart_le {d k : ℕ} (t : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) (u : ℕ) :
    gWith (HasSupportedTailChart d t hk u) (2 ^ ((t + 1 + k) + d)) ≤
      2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + 2 * t * min ((t + 1) * 2) d -
        (d.choose 3 - (d - 2).choose 3) - (d - min ((t + 1) * 2) d).choose 2) := by
  let a := min ((t + 1) * 2) d
  let S := {A : Fin d → Fin k → ZMod 2 // HasBinaryArraySupport a 2 A}
  let A := {A : Fin t → Fin d → Fin k → ZMod 2 // ∀ l, HasBinaryArraySupport a 2 (A l)}
  let encode (q : A) : Fin t → S := fun l => ⟨q.val l, q.property l⟩
  have hinj : Function.Injective encode := by
    intro q q' h
    apply Subtype.ext
    funext l
    exact congrArg (fun f : Fin t → S => (f l).val) h
  have hcount : Nat.card A ≤ 2 ^ (2 * t * a) := calc
    _ ≤ Nat.card (Fin t → S) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card S ^ t := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (2 ^ (a * 2)) ^ t := Nat.pow_le_pow_left
      (card_binaryArrays_with_support_le (min_le_right ((t + 1) * 2) d) (by omega)) t
    _ = _ := by
      rw [← pow_mul]
      congr 1
      ac_rfl
  have h := gWith_fixedExteriorChart_le hd (by omega) _ hcount
    (sixteenTailPairEmbedding (min_le_right ((t + 1) * 2) d)) (⟨2, hk⟩ : Fin k) (by rfl)
    (fun p => binaryAlternatingEntry u p.val.1.val p.val.2.val)
  have hcard : Nat.card (SixteenTailPair d a) = (d - a).choose 2 := by
    rw [Nat.card_eq_fintype_card]
    exact card_strictPair (d - a)
  rw [hcard] at h
  exact h

/-- All additional scalar actions are supported in an eight-row, two-column
rectangle, and the third lower column has a canonical alternating table on the tail. -/
def HasSixteenSupportedTailChart {k : ℕ} (d : ℕ) (hk : 3 ≤ k) (t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSupportedTailChart d 3 hk t G

/-- The fixed alternating table bound for a central layer of order sixteen. -/
theorem gWith_sixteenSupportedTailChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 3 ≤ k) (t : ℕ) :
    gWith (HasSixteenSupportedTailChart d hk t) (2 ^ ((4 + k) + d)) ≤
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * min 8 d -
        (d.choose 3 - (d - 2).choose 3) - (d - min 8 d).choose 2) :=
  gWith_supportedTailChart_le 3 hd hk t

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_sixteenSupportedTailChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenSupportedTailChart_le
