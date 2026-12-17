module

public import Erdos1160.TwoGroupTable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic

/-!
# Finite exponents for the high-rank order-eight third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def highScalarOrderEightBounds (n d : ℕ) : Prop :=
  let k := n - d - 3
  let D := d * (d + 1) / 2
  let S₄ := d.choose 3 - (d - 4).choose 3
  let S₅ := d.choose 3 - (d - 5).choose 3
  let E := twoGroupBound n / 4 - 36
  (k * D - S₄ - (d - 1).choose 2 + 3 * D + 3 * k + 2 * d * k ≤ E) ∧
    (k * D - S₄ + 3 * D + 3 * k + 8 * d ≤ E) ∧
    (5 ≤ d → 5 ≤ k → k * D - S₅ + 3 * D + 3 * k + 2 * d * k +
      Nat.clog 2 (d + 1) ≤ E)

private instance highScalarOrderEightBoundsDecidable (n d : ℕ) :
    Decidable (highScalarOrderEightBounds n d) := by
  unfold highScalarOrderEightBounds
  infer_instance

set_option maxRecDepth 2000 in
private theorem highScalarOrderEightBounds_certificate :
    ∀ a : Fin 5, ∀ d : Fin 52, 4 ≤ d.val → 4 ≤ 47 + a.val - d.val - 3 →
      highScalarOrderEightBounds (47 + a.val) d.val := by
  decide +kernel

/-- The three high-rank chart exponents leave 36 bits below the finite table bound. -/
theorem highScalarOrderEightExponents_le {n d : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hd : 4 ≤ d) (hk : 4 ≤ n - d - 3) :
    let k := n - d - 3
    let D := d * (d + 1) / 2
    let S₄ := d.choose 3 - (d - 4).choose 3
    let S₅ := d.choose 3 - (d - 5).choose 3
    let E := twoGroupBound n / 4 - 36
    (k * D - S₄ - (d - 1).choose 2 + 3 * D + 3 * k + 2 * d * k ≤ E) ∧
      (k * D - S₄ + 3 * D + 3 * k + 8 * d ≤ E) ∧
      (5 ≤ d → 5 ≤ k → k * D - S₅ + 3 * D + 3 * k + 2 * d * k +
        Nat.clog 2 (d + 1) ≤ E) := by
  let a : Fin 5 := ⟨n - 47, by omega⟩
  let b : Fin 52 := ⟨d, by omega⟩
  have ha : 47 + a.val = n := by dsimp [a]; omega
  have h := highScalarOrderEightBounds_certificate a b hd (by rwa [ha])
  rwa [ha] at h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.highScalarOrderEightExponents_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.highScalarOrderEightExponents_le
