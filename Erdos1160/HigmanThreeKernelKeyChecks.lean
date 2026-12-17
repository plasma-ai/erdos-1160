module

public import Erdos1160.BinaryPivotCertificate
public import Erdos1160.HigmanThreeKernelData

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Image
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Distinct image certificates for binary three-dimensional kernels

The image code sums the powers of two indexed by the eight words in the
subspace. Strict increase along the witness table proves distinctness.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open Erdos1160.BinaryPivot (xorWords)

namespace Erdos1160.Higman

def threeKernelApplyWords {m : ℕ} (b : Fin m → ℕ) (w : ℕ) : ℕ :=
  xorWords (List.ofFn fun i => if w.testBit i.val then b i else 0)

def threeKernelWords (b : Fin 3 → ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin 8)).image fun w => threeKernelApplyWords b w.val % 64

def threeKernelKey (b : Fin 3 → ℕ) : ℕ := ∑ w ∈ threeKernelWords b, 2 ^ w

def threeKernelImageSeed (i : Fin 1395) : Fin 28 := Fin.ofNat 28 (threeKernelImage i / 168)

def threeKernelImageMatrix (i : Fin 1395) : Fin 168 := Fin.ofNat 168 (threeKernelImage i)

def threeKernelPackedQColumn (i : Fin 168) (j : Fin 6) : ℕ :=
  (threeKernelQuadraticMatrix i >>> (6 * j.val)) % 64

def threeKernelImageWords (i : Fin 1395) (j : Fin 3) : ℕ :=
  threeKernelApplyWords (threeKernelPackedQColumn (threeKernelImageMatrix i)) (threeKernelSeed (threeKernelImageSeed i) j)

private def orderedKeyAt (n : ℕ) : Prop :=
  threeKernelKey (threeKernelImageWords (Fin.ofNat 1395 n)) <
    threeKernelKey (threeKernelImageWords (Fin.ofNat 1395 (n + 1)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem kernel_key_succ_blocks (b : Fin 30) :
    ∀ j : Fin 48, b.val * 48 + j.val < 1394 →
      orderedKeyAt (b.val * 48 + j.val) := by
  fin_cases b <;> unfold orderedKeyAt <;> decide +kernel

private theorem kernel_key_succ (i : Fin 1394) :
    threeKernelKey (threeKernelImageWords i.castSucc) < threeKernelKey (threeKernelImageWords i.succ) := by
  let b : Fin 30 := ⟨i.val / 48, by omega⟩
  let j : Fin 48 := ⟨i.val % 48, by omega⟩
  have hb : b.val * 48 + j.val = i.val := by
    dsimp [b, j]
    omega
  have h := kernel_key_succ_blocks b j (by omega)
  rw [hb] at h
  have hleft : Fin.ofNat 1395 i.val = i.castSucc := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  have hright : Fin.ofNat 1395 (i.val + 1) = i.succ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  simpa only [orderedKeyAt, hleft, hright] using h

theorem three_kernel_key_strict_mono : StrictMono (fun i : Fin 1395 => threeKernelKey (threeKernelImageWords i)) :=
  Fin.strictMono_iff_lt_succ.mpr kernel_key_succ

end Erdos1160.Higman
