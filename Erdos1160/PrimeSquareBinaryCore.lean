module

public import Erdos1160.PrimeSquareBinaryKernel
public import Erdos1160.PrimeSquareQuotientCover

import Erdos1160.External.Burnside.Burnside
import all Erdos1160.OddExtensionFibers
import all Erdos1160.Order25600CoreQuotients

/-!
# Counting by the binary core at odd part a prime square

For each possible order of the core we use a list of semidirect
quotients. Both the quotient list and the extension bound allow
the binary complement to be trivial.
-/

@[expose] public section

open Finset

namespace Erdos1160.SquareKernel

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def estimate (a M : ℕ) (K L : ℕ → ℕ) : ℕ :=
  ∑ u : Fin (a + 1), M * (K (a - u.val) *
    cost (L (a - u.val)) (a - u.val) u.val (min 3 u.val))

theorem count_le {p a M : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hM : 2 * (2 * p ^ 2) ^ 3 ≤ M) (K L : ℕ → ℕ)
    (hK : ∀ r ≤ a, g (2 ^ r) ≤ K r)
    (hL : ∀ r ≤ a, ∀ (N : Type) [Group N] [Finite N], Nat.card N = 2 ^ r →
      ∀ R : Sylow p (MulAut N), Nat.card R ≤ L r) :
    g (2 ^ a * p ^ 2) ≤ estimate a M K L := by
  classical
  let n := 2 ^ a * p ^ 2
  let D (u : ℕ) := primeSquareQuotientCover p u hp2
  let Q (u : ℕ) (i : (D u).Index) :=
    (D u).kernel i ⋊[(D u).action i] (D u).complement i
  let P (u : Fin (a + 1)) (G : FiniteGrp.{0}) :=
    ∃ i : (D u.val).Index, ExtensionOfKernelOrder (2 ^ (a - u.val)) (Q u.val i) G
  have hsum : g n ≤ ∑ u, gWith (P u) n := by
    have h : gWith (fun _ => True) n ≤ ∑ u, gWith (P u) n := by
      apply gWith_le_sum_of_cover
      intro G hG _
      let : Group.IsSolvable G := burnside_solvable (p := 2) (q := p) (a := a) (b := 2) hG
      let B : Sylow 2 G := default
      obtain ⟨u, hu, hcore, hQ, H, hHreg, hH, hcentral⟩ :=
        Order25600.core_model B hp2 (a := a) hG
      let : H.Normal := hHreg
      obtain ⟨i, ⟨e⟩⟩ := (D u).covers hQ H hH hcentral
      refine ⟨⟨u, Nat.lt_succ_of_le hu⟩, i, ?_⟩
      change ExtensionOfKernelOrder (2 ^ (a - u)) (Q u i) G
      rw [← hcore]
      exact extensionOfKernelOrder_of_quotient B.normalCore e
    simpa only [gWith, and_true, g] using h
  refine hsum.trans (sum_le_sum fun u _ => ?_)
  let r := a - u.val
  let W := K r * cost (L r) r u.val (min 3 u.val)
  let : Finite (D u.val).Index := (D u.val).finiteIndex
  let : Fintype (D u.val).Index := Fintype.ofFinite _
  have hn : 2 ^ r * (p ^ 2 * 2 ^ u.val) = n := by
    rw [mul_comm (p ^ 2), ← mul_assoc, ← pow_add]
    dsimp only [r, n]
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ u.isLt)]
  have hpoint (i : (D u.val).Index) :
      gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n ≤ W := by
    rw [← hn]
    exact (fixed_quotient ((D u.val).action i) hp2 ((D u.val).card_kernel i)
      (hL r (Nat.sub_le _ _)) ((D u.val).card_complement i)
      ((D u.val).rank_complement i)).trans (Nat.mul_le_mul_right _ (hK r (Nat.sub_le _ _)))
  calc
    _ ≤ ∑ i : (D u.val).Index, gWith (ExtensionOfKernelOrder (2 ^ r) (Q u.val i)) n :=
      gWith_le_sum_of_cover _ _ _ (fun _ _ h => h)
    _ ≤ ∑ _i : (D u.val).Index, W := sum_le_sum fun i _ => hpoint i
    _ = Nat.card (D u.val).Index * W := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
      rfl
    _ ≤ M * W := Nat.mul_le_mul_right _ ((D u.val).card_index_le.trans hM)

end Erdos1160.SquareKernel

/-- info: 'Erdos1160.SquareKernel.count_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SquareKernel.count_le
