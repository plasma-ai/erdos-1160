module

public import Erdos1160.HigmanClassTwoCount
public import Erdos1160.HigmanLinearAutOrder

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

/-- Burnside's average of the fixed counts for spanning coefficients. -/
noncomputable def spanningBurnsideCount (d k : ℕ) : ℕ := by
  let : Finite ((Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)) := finite_addAut d
  let : Finite ((Fin k → ZMod 2) ≃+ (Fin k → ZMod 2)) := finite_addAut k
  let : Fintype (BinaryCoordinateChange d k) := Fintype.ofFinite _
  exact (∑ g : BinaryCoordinateChange d k, Nat.card (MulAction.fixedBy (SpanningFamily d k) g)) /
    (glCard d * glCard k)

open Classical in
/-- The fixed-count average is the number of classes at those dimensions. -/
theorem spanningBurnsideCount_eq (d k : ℕ) :
    spanningBurnsideCount d k = #((spanning d k).image (hclass d k)) := by
  let : Finite ((Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)) := finite_addAut d
  let : Finite ((Fin k → ZMod 2) ≃+ (Fin k → ZMod 2)) := finite_addAut k
  let : Fintype (BinaryCoordinateChange d k) := Fintype.ofFinite _
  change (∑ g : BinaryCoordinateChange d k, Nat.card (MulAction.fixedBy (SpanningFamily d k) g)) /
    (glCard d * glCard k) = _
  rw [← spanning_classes_mul_glCard_eq_sum_fixedBy d k]
  have hpos : 0 < glCard d * glCard k := card_binaryCoordinateChange d k ▸ Nat.card_pos
  exact Nat.mul_div_cancel _ hpos

/-- The full class count for central elementary squares is a sum of exact
Burnside averages over the possible binary coordinate dimensions. -/
theorem central_elementary_square_count_eq_burnside (n : ℕ) :
    gWith (fun G => HasCentralElementarySquares G) (2 ^ n) =
      ∑ d ∈ range (n + 1), spanningBurnsideCount d (n - d) := by
  rw [central_elementary_square_count_eq_sum]
  exact sum_congr rfl (fun d _ => (spanningBurnsideCount_eq d (n-d)).symm)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_elementary_square_count_eq_burnside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_elementary_square_count_eq_burnside
