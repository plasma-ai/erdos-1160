module

public import Erdos1160.LargePrimeThreeModFourTail
public import Erdos1160.NormalSolvableHall
public import Erdos1160.NormalSylowTwoNilpotentComplementCount
public import Erdos1160.PrimeAffineExtensionCount
public import Erdos1160.SolvablePrimeCoreSplit

import all Erdos1160.OddExtensionFibers
import Mathlib.Tactic.GCongr

/-!
# Large solvable groups with prime odd part
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

local instance largeSolvablePrimeTailPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The solvable groups with neither of the previously counted normal Hall
families. -/
def SolvablePrimeResidual (p : ℕ) (G : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable G ∧ ¬ HasNormalSolvable p G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement p G

/-- The Sylow two-core leaves at most one faithful split quotient for each
possible core order. -/
theorem gWith_solvablePrimeResidual_le (k p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    gWith (SolvablePrimeResidual p) (2 ^ (k + 1) * p) ≤
      2 ^ (k ^ 2 + 4 * k) * g (2 ^ k) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let n := 2 ^ (k + 1) * p
  let u (r : Fin (k + 1)) := k + 1 - r.val
  let A (r : Fin (k + 1)) := CyclicPrime (2 ^ u r) →* MulAut (CyclicPrime p)
  let φ (r : Fin (k + 1)) : A r :=
    if h : ∃ ψ : A r, Function.Injective ψ then h.choose else 1
  let Q (r : Fin (k + 1)) := CyclicPrime p ⋊[φ r] CyclicPrime (2 ^ u r)
  let P (r : Fin (k + 1)) := ExtensionOfKernelOrder (2 ^ r.val) (Q r)
  have hsplit (r : Fin (k + 1)) : r.val + u r = k + 1 := by
    dsimp only [u]
    omega
  have hn (r : Fin (k + 1)) : 2 ^ r.val * (p * 2 ^ u r) = n := by
    rw [mul_comm p, ← mul_assoc, ← pow_add, hsplit r]
  have hcover : gWith (SolvablePrimeResidual p) n ≤ ∑ r, gWith (P r) n := by
    apply gWith_le_sum_of_cover
    rintro G hG ⟨hsolv, _, hno⟩
    let : Group.IsSolvable G := hsolv
    let B : Sylow 2 G := default
    have hnon : ¬ (B : Subgroup G).Normal := by
      intro hB
      let D : Sylow p G := default
      have hD := (sylow_card_index_of_card_eq_two_pow_mul_prime D hp2 hG).1
      exact hno ⟨⟨B, hB⟩, D.toSubgroup, hD, D.isPGroup'.isNilpotent⟩
    obtain ⟨b, hb, hB, _, ψ, hψ, ⟨e⟩⟩ := solvable_prime_sylow_two_core_split B hp2 hG
    have hb0 : b ≠ 0 := by
      intro hz
      have hi := B.normalCore.index_eq_card.trans hB
      rw [hz, pow_zero, one_mul] at hi
      have hindex := (sylow_card_index_of_card_eq_prime_pow_mul B hG
        (hp.odd_of_ne_two hp2).not_two_dvd_nat).2
      have he := Subgroup.eq_of_index_dvd_index B.normalCore_le (by rw [hi, hindex])
      exact hnon (he ▸ (inferInstance : B.normalCore.Normal))
    let r : Fin (k + 1) := ⟨k + 1 - b, by omega⟩
    have hu : u r = b := by dsimp only [u, r]; omega
    have hcore : Nat.card B.normalCore = 2 ^ r.val := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.two_pow_pos b) hp.pos)
      rw [← hB, ← B.normalCore.index_eq_card, B.normalCore.card_mul_index, hG]
      rw [B.normalCore.index_eq_card, hB, ← mul_assoc, ← hu, ← pow_add, hsplit r]
    have hs : ∃ ψ : A r, Function.Injective ψ ∧
        Nonempty ((G ⧸ B.normalCore) ≃* (CyclicPrime p ⋊[ψ] CyclicPrime (2 ^ u r))) := by
      dsimp only [A]
      rw [hu]
      exact ⟨ψ, hψ, ⟨e⟩⟩
    obtain ⟨ψ', hψ', ⟨e'⟩⟩ := hs
    have hex : ∃ χ : A r, Function.Injective χ := ⟨ψ', hψ'⟩
    have hφ : Function.Injective (φ r) := by
      simp only [φ, dite_eq_left hex]
      exact hex.choose_spec
    obtain ⟨e''⟩ := semidirectProduct_mulEquiv_of_injective_actions ψ' (φ r) hψ' hφ
    refine ⟨r, ?_⟩
    change ExtensionOfKernelOrder (2 ^ r.val) (Q r) G
    rw [← hcore]
    exact extensionOfKernelOrder_of_quotient B.normalCore (e'.trans e'')
  have hcount (r : Fin (k + 1)) :
      gWith (P r) n ≤ 2 ^ (k ^ 2 + 3 * k) * g (2 ^ k) := by
    rw [← hn r]
    have h := gWith_extensionOfKernelOrder_primeAffine_le (φ r) hp2 r.val
    have hr : r.val ≤ k := Nat.le_of_lt_succ r.isLt
    calc
      _ ≤ 2 ^ (r.val ^ 2 + 3 * r.val) * g (2 ^ r.val) := by
        simpa only [P, Q, mul_comm (g (2 ^ r.val)), pow_two] using h
      _ ≤ _ := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by gcongr)) (g_pow_mono hr)
  calc
    _ ≤ ∑ r, gWith (P r) n := hcover
    _ ≤ ∑ _r : Fin (k + 1), 2 ^ (k ^ 2 + 3 * k) * g (2 ^ k) := sum_le_sum fun r _ => hcount r
    _ = (k + 1) * (2 ^ (k ^ 2 + 3 * k) * g (2 ^ k)) := by simp
    _ ≤ 2 ^ k * (2 ^ (k ^ 2 + 3 * k) * g (2 ^ k)) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by rw [← mul_assoc, ← pow_add, show k + (k ^ 2 + 3 * k) = k ^ 2 + 4 * k by omega]

/-- The two modulo-four cases use a single bound at each even order with
prime odd part. -/
theorem mul_sum_large_prime_mixed_classes_le {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ (oddPart n).Prime ∧ 2 ∣ n,
      if oddPart n % 4 = 3 then
        gWith (fun G => ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n
      else gWith (SolvablePrimeResidual (oddPart n)) n) ≤ g (2 ^ m) := by
  apply mul_sum_large_prime_dihedral_classes_le hpower _ hm hM hbudget
  intro k p hp17 hp
  have hp2 : p ≠ 2 := by omega
  have hodd : oddPart (2 ^ (k + 1) * p) = p := by
    rw [oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two
      (hp.odd_of_ne_two hp2).not_two_dvd_nat]
  by_cases hp4 : p % 4 = 3
  · simpa only [hodd, ite_eq_left hp4] using
      gWith_nonnormal_two_prime_three_mod_four_le k p hp hp4
  · simp only [hodd, ite_eq_right hp4]
    exact (gWith_solvablePrimeResidual_le k p hp hp2).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_prime_mixed_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_prime_mixed_classes_le
