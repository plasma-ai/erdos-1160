module

public import Erdos1160.HigmanGroup
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

/-- Multiply the chosen lifts in decreasing coordinate order. -/
def bitWord : {d : ℕ} → (Fin d → G) → (Fin d → ZMod 2) → G
  | 0, _, _ => 1
  | _d + 1, a, v => bitWord (a ∘ Fin.succ) (Fin.tail v) * a 0 ^ (v 0).val

@[simp]
theorem bitWord_zero {d : ℕ} (a : Fin d → G) : bitWord a 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bitWord]
    change bitWord (a ∘ Fin.succ) 0 * a 0 ^ 0 = _
    simp [ih]

/-- A commutative image of the word is the product of its coordinate images. -/
theorem map_bitWord {Q : Type*} [CommGroup Q] (π : G →* Q) {d : ℕ}
    (a : Fin d → G) (v : Fin d → ZMod 2) :
    π (bitWord a v) = ∏ j, π (a j) ^ (v j).val := by
  induction d with
  | zero => simp [bitWord]
  | succ d ih =>
    rw [bitWord, map_mul, map_pow, ih, Fin.prod_univ_succ, mul_comm]
    rfl

/-- Chosen coordinate lifts recover the vector after projecting the word. -/
theorem map_bitWord_coordinates {d : ℕ} (π : G →* Multiplicative (Fin d → ZMod 2))
    (a : Fin d → G) (ha : ∀ j, π (a j) = Multiplicative.ofAdd (Pi.single j 1))
    (v : Fin d → ZMod 2) : π (bitWord a v) = Multiplicative.ofAdd v := by
  rw [map_bitWord]
  simp only [ha]
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  have hv (j : Fin d) : (v j).val • (Pi.single j 1 : Fin d → ZMod 2) = Pi.single j (v j) := by
    rcases zmod_two_cases (v j) with h | h <;> simp [h, ZMod.val_one_eq_one_mod]
  simp only [toAdd_pow, toAdd_ofAdd, hv]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

private theorem bit_correction (ι : Multiplicative W →* G) (g x : G) (r : W)
    (h : g * x = x * g * ι (Multiplicative.ofAdd r)) (e : ZMod 2) :
    g * x ^ e.val = x ^ e.val * g * ι (Multiplicative.ofAdd (e • r)) := by
  rcases zmod_two_cases e with rfl | rfl
  · simp
  · simpa [ZMod.val_one_eq_one_mod] using h

/-- Moving a lift through the word adds its correction for each nonzero bit. -/
theorem mul_bitWord_of_corrections (ι : Multiplicative W →* G)
    (hι : ∀ (w : W) (g : G), Commute (ι (Multiplicative.ofAdd w)) g)
    {d : ℕ} (a : Fin d → G) (v : Fin d → ZMod 2) (g : G) (r : Fin d → W)
    (h : ∀ j, g * a j = a j * g * ι (Multiplicative.ofAdd (r j))) :
    g * bitWord a v = bitWord a v * g * ι (Multiplicative.ofAdd (∑ j, v j • r j)) := by
  induction d with
  | zero => simp [bitWord]
  | succ d ih =>
    rw [bitWord, Fin.sum_univ_succ]
    let s := ∑ j : Fin d, v j.succ • r j.succ
    let u := bitWord (a ∘ Fin.succ) (Fin.tail v)
    let x := a 0 ^ (v 0).val
    have hu : g * u = u * g * ι (Multiplicative.ofAdd s) :=
      ih (a ∘ Fin.succ) (Fin.tail v) (r ∘ Fin.succ) (fun j => h j.succ)
    have hx := bit_correction ι g (a 0) (r 0) (h 0) (v 0)
    change g * (u * x) = u * x * g * ι (Multiplicative.ofAdd (v 0 • r 0 + s))
    calc
      _ = u * g * ι (Multiplicative.ofAdd s) * x := by rw [← mul_assoc, hu]
      _ = u * (g * x) * ι (Multiplicative.ofAdd s) := by
        simp only [mul_assoc, (hι s x).eq]
      _ = u * x * g * ι (Multiplicative.ofAdd (v 0 • r 0)) * ι (Multiplicative.ofAdd s) := by
        rw [hx]
        simp only [mul_assoc, x]
      _ = _ := by
        rw [mul_assoc (u * x * g), ← map_mul]
        rfl

end Erdos1160.Higman
