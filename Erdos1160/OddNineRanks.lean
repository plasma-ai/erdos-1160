module

public import Erdos1160.OddNineCore

import all Erdos1160.OddNineCore
import all Erdos1160.Order9216CoreCount
import all Erdos1160.Order2304NormalSubgroups
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Summing the core bound by generator rank for odd part nine

The core order is `2 ^ (a - b)` with `1 ≤ b ≤ 4`. Rank at least four
is forced by the order-nine action. Only kernels of a given rank pay
the corresponding automorphism bound.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.OddNine

private def weight (a : ℕ) (i : Fin 4) (r : ℕ) : ℕ :=
  let b := i.val + 1
  let n := a - b
  let B := 3 ^ (r / 2 + (r / 2).factorial.factorization 3)
  let D := 2 ^ (r * (r - 1) / 2 + r * (n - r))
  let C := 2 ^ (n - 4)
  order9216QuotientCap i * (B ^ 2 * D ^ min b 2 * C ^ (b + 1).choose 2)

private def coreAt (a : ℕ) (i : Fin 4) (r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - (i.val + 1)) ∧ Group.rank N = r ∧
    CoreQuotientExtension (i.val + 1) N G

def RankBounds (a : ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ n, a - 4 ≤ n → n < a → ∀ r, 4 ≤ r → r ≤ n →
    gWith (fun N => Group.rank N = r) (2 ^ n) ≤ C n r

variable {a : ℕ} {C : ℕ → ℕ → ℕ}

private theorem core_at_le (ha : 8 ≤ a) (hC : RankBounds a C) (i : Fin 4) (r : ℕ)
    (hr₀ : 4 ≤ r) :
    gWith (coreAt a i r) (2 ^ a * 9) ≤
      if r ≤ a - (i.val + 1) then C (a - (i.val + 1)) r * weight a i r else 0 := by
  let b := i.val + 1
  let n := a - b
  have hb : 1 ≤ b ∧ b ≤ 4 := by dsimp [b]; omega
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr]
    have hf : 2 ^ n ≤ 16 * 2 ^ (n - 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le (by dsimp [n]; omega)]
    have h := core_count_le (fun N => Group.rank N = r)
      (a := a) (b := b) (B := 3 ^ (r / 2 + (r / 2).factorial.factorization 3))
      (D := 2 ^ (r * (r - 1) / 2 + r * (n - r))) (C := 2 ^ (n - 4))
      (by omega) hf
      (fun N hN hR S => by
        rw [← hR]
        exact Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
          (IsPGroup.of_card hN) S))
      (fun N hN hR U _ => hR ▸ card_normalizerSylowTwo_binary_le_of_rank hN U)
    have hk := hC n (by dsimp [n]; omega) (by dsimp [n]; omega) r hr₀ hr
    exact h.trans (Nat.mul_le_mul hk (Nat.mul_le_mul_right _ (quotient_cap i)))
  · rw [ite_eq_right hr]
    have he : classesWith (coreAt a i r) (2 ^ a * 9) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨E, ⟨_, N, hN, hR, _⟩, rfl⟩
      exact hr (hR ▸ rank_le_of_card_two_pow N hN)
    change (classesWith (coreAt a i r) (2 ^ a * 9)).ncard ≤ _
    rw [he, Set.ncard_empty]

private def mixedCore (a : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ b, (1 ≤ b ∧ b ≤ 4) ∧ ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) ∧
    4 ≤ Group.rank N ∧ CoreQuotientExtension b N E

private def mixedCost (a : ℕ) (C : ℕ → ℕ → ℕ) : ℕ :=
  ∑ k : Fin 4 × Fin (a - 4),
    let n := a - (k.1.val + 1)
    let r := 4 + k.2.val
    if r ≤ n then C n r * weight a k.1 r else 0

private theorem mixed_le (ha : 8 ≤ a) (hC : RankBounds a C) :
    gWith (mixedCore a) (2 ^ a * 9) ≤ mixedCost a C := by
  let F (k : Fin 4 × Fin (a - 4)) := coreAt a k.1 (4 + k.2.val)
  calc
    _ ≤ ∑ k, gWith (F k) (2 ^ a * 9) := by
      apply Higman.gWith_le_sum_of_order_cover F
      rintro E _ ⟨b, ⟨hb, hb'⟩, N, hN, hR, hcore⟩
      have hr := rank_le_of_card_two_pow N hN
      let i : Fin 4 := ⟨b - 1, by omega⟩
      let j : Fin (a - 4) := ⟨Group.rank N - 4, by omega⟩
      refine ⟨(i, j), N, ?_, ?_, ?_⟩
      · simpa only [show i.val + 1 = b by dsimp [i]; omega] using hN
      · dsimp [j]
        omega
      · simpa only [show i.val + 1 = b by dsimp [i]; omega] using hcore
    _ ≤ mixedCost a C :=
      sum_le_sum fun k _ => core_at_le ha hC k.1 (4 + k.2.val) (by omega)

/-- Count all four families with the indicated bounds for binary groups
and groups of odd part three. -/
private theorem count_le (ha : 8 ≤ a) (hC : RankBounds a C) {A B D : ℕ}
    (hA : g (2 ^ a) ≤ A) (hB : g (2 ^ a * 3) ≤ B) (hD : 0 < D)
    (hpart : ∀ r : Fin (a + 1), 3 ^ (r.val / 2 + (r.val / 2).factorial.factorization 3) ≤ D) :
    g (2 ^ a * 9) ≤ A * (2 * D ^ 2) + (B * (2 ^ a * 3) +
      (A * 2 ^ a + A * 16 ^ a + mixedCost a C)) := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![HasNormalSylowTwo, HasNormalThree,
    fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9, mixedCore a]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 2 ^ a * 9) (P := fun _ => True) (by
    intro E hE _
    rcases normal_cases E hE with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩)
  have hthree : gWith (F 1) (2 ^ a * 9) ≤ B * (2 ^ a * 3) := by
    have hu := normal_three_odd_nine_le (2 ^ a) ((by decide : Nat.Coprime 2 3).pow_left a)
    rw [show 3 * (3 * 2 ^ a) = 2 ^ a * 9 by ring, mul_comm 3] at hu
    exact hu.trans (Nat.mul_le_mul_right _ hB)
  have hsum : g (2 ^ a * 9) ≤ gWith (F 0) (2 ^ a * 9) + (gWith (F 1) (2 ^ a * 9) +
      (gWith (F 2) (2 ^ a * 9) + gWith (F 3) (2 ^ a * 9))) := by
    have h₀ : gWith (fun _ => True) (2 ^ a * 9) = g (2 ^ a * 9) := by simp [gWith, g]
    rw [h₀] at h
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) by decide]
      using h
  refine hsum.trans (Nat.add_le_add ?_ (Nat.add_le_add hthree (Nat.add_le_add ?_ (mixed_le ha hC))))
  · exact (normal_two_le a D hD hpart).trans (Nat.mul_le_mul_right _ hA)
  · exact (normal_nine_binary_complement_le a).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hA))

end Erdos1160.OddNine
