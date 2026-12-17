module

public import Erdos1160.HigmanBinaryRankBoundedArrays

import Erdos1160.HigmanGeometricCardinality

/-!
# Counting binary arrays by their row spaces
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private theorem rowSpaceExponent_le {d k r s : ℕ} (hd : r ≤ d) (hk : r ≤ k) (hs : s ≤ r) :
    s * (k - s) + s * d ≤ r * (d + k - r) := by
  let c := (d - r) + (k - s)
  have hleft : k - s + d = c + r := by dsimp [c]; omega
  have hright : d + k - r = c + s := by dsimp [c]; omega
  rw [← Nat.mul_add, hleft, hright, Nat.mul_add s c r, Nat.mul_add r c s, Nat.mul_comm s r]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right c hs) _

/-- Count arrays by their row spaces, then choose each row in that subspace. -/
theorem card_binaryRankBoundedArray_le_gaussian {r d k : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    Nat.card {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A} ≤
      (r + 1) * 4 * 2 ^ (r * (d + k - r)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin k → ZMod 2
  let I := Fin (r + 1)
  let W (s : I) := DimSubspace V s.val
  let Rows (s : I) := Σ S : W s, Fin d → S.val
  let Code := Σ s : I, Rows s
  let X := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A}
  let encode (A : X) : Code :=
    ⟨⟨Module.finrank (ZMod 2) (binaryArrayLinearMap A.val).range, Nat.lt_succ_of_le A.property⟩,
      ⟨⟨(binaryArrayLinearMap A.val).range, rfl⟩,
        fun i => ⟨binaryArrayLinearMap A.val (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩⟩⟩
  let decode (c : Code) : Fin d → V := fun i => (c.2.2 i).val
  have hinj : Function.Injective encode := by
    intro A A' h
    apply Subtype.ext
    simpa only [encode, decode, binaryArrayLinearMap_apply_single] using congrArg decode h
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun S : Submodule (ZMod 2) V => (S : Set V)) SetLike.coe_injective
  let : ∀ s : I, Finite (Rows s) := fun _ => inferInstance
  let B := 4 * 2 ^ (r * (d + k - r))
  have hrows (s : I) : Nat.card (Rows s) ≤ B := by
    let : Fintype (W s) := Fintype.ofFinite _
    have hS (S : W s) : Nat.card (Fin d → S.val) = 2 ^ (s.val * d) := by
      rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := ZMod 2),
        Nat.card_zmod, S.property, ← pow_mul]
    calc
      _ = ∑ S : W s, Nat.card (Fin d → S.val) := Nat.card_sigma
      _ = gaussCard k s.val * 2 ^ (s.val * d) := by
        rw [Finset.sum_const_nat (fun S _ => hS S), Finset.card_univ, ← Nat.card_eq_fintype_card]
        rfl
      _ ≤ (4 * 2 ^ (s.val * (k - s.val))) * 2 ^ (s.val * d) :=
        Nat.mul_le_mul_right _ (gaussCard_le_four_pow k s.val)
      _ = 4 * 2 ^ (s.val * (k - s.val) + s.val * d) := by rw [pow_add, Nat.mul_assoc]
      _ ≤ B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (rowSpaceExponent_le hd hk (Nat.le_of_lt_succ s.isLt)))
  calc
    _ ≤ Nat.card Code := Nat.card_le_card_of_injective encode hinj
    _ = ∑ s : I, Nat.card (Rows s) := Nat.card_sigma
    _ ≤ ∑ _s : I, B := Finset.sum_le_sum fun s _ => hrows s
    _ = _ := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
      exact (Nat.mul_assoc _ _ _).symm

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_binaryRankBoundedArray_le_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_binaryRankBoundedArray_le_gaussian
