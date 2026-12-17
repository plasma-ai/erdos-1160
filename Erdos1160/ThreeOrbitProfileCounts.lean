module

public import Erdos1160.OrbitProfileWords
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Three orbit sizes in a permutation action -/

@[expose] public section

namespace Erdos1160

def threeOrbitWeight {α β γ : Type} (k : ℕ) : α ⊕ β ⊕ γ → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (fun _ => k))

theorem card_threeOrbitProfileWords_le (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {N k a b c : ℕ} (B : ℕ → ℕ)
    (ha : Nat.card α ≤ a) (hb : Nat.card β ≤ b) (hc : Nat.card γ ≤ c) (h0 : 1 ≤ B 0)
    (hs : ∀ n : Fin (N+1), 0 < n.val →
      a * B (n.val-1) + b * (if 2 ≤ n.val then B (n.val-2) else 0) +
      c * (if k ≤ n.val then B (n.val-k) else 0) ≤ B n.val) :
    (orbitProfileWords (threeOrbitWeight (α := α) (β := β) (γ := γ) k) N N).card ≤ B N := by
  apply card_orbitProfileWords_le _ B h0 _ _ _ (le_refl N)
  intro n hn hp
  have bound := hs ⟨n, by omega⟩ hp
  change a * B (n-1) + b * (if 2 ≤ n then B (n-2) else 0) +
    c * (if k ≤ n then B (n-k) else 0) ≤ B n at bound
  apply le_trans _ bound
  have ha' : Fintype.card α ≤ a := Nat.card_eq_fintype_card (α := α) ▸ ha
  have hb' : Fintype.card β ≤ b := Nat.card_eq_fintype_card (α := β) ▸ hb
  have hc' : Fintype.card γ ≤ c := Nat.card_eq_fintype_card (α := γ) ▸ hc
  by_cases h2 : 2 ≤ n <;> by_cases hk : k ≤ n <;>
    simp [threeOrbitWeight,Fintype.sum_sum_type,h2,hk,show 1 ≤ n from hp,Nat.add_assoc] <;> gcongr

theorem card_orbit_profiles_twenty_le (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ha : Nat.card α ≤ 1) (hb : Nat.card β ≤ 4) (hc : Nat.card γ ≤ 1) :
    (orbitProfileWords (threeOrbitWeight (α := α) (β := β) (γ := γ) 4) 9 9).card ≤ 3210 := by
  exact card_threeOrbitProfileWords_le α β γ (fun n => [1,1,5,9,30,67,192,469,1267,3210][n]!) ha hb hc
    (by decide) (by decide +kernel)

theorem card_orbit_profiles_one_twenty_le (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ha : Nat.card α ≤ 1) (hb : Nat.card β ≤ 8) (hc : Nat.card γ ≤ 32) :
    (orbitProfileWords (threeOrbitWeight (α := α) (β := β) (γ := γ) 4) 3 3).card ≤ 17 := by
  exact card_threeOrbitProfileWords_le α β γ (fun n => [1,1,9,17][n]!) ha hb hc (by decide) (by decide +kernel)

theorem card_orbit_profiles_three_twenty_le (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ha : Nat.card α ≤ 1) (hb : Nat.card β ≤ 64) (hc : Nat.card γ ≤ 2048) :
    (orbitProfileWords (threeOrbitWeight (α := α) (β := β) (γ := γ) 4) 7 7).card ≤ 1884545 := by
  exact card_threeOrbitProfileWords_le α β γ (fun n => [1,1,65,129,6337,16641,555329,1884545][n]!) ha hb hc
    (by decide) (by decide +kernel)

theorem card_orbit_profiles_seven_twenty_le (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ha : Nat.card α ≤ 80) (hb : Nat.card β ≤ 1280) (hc : Nat.card γ ≤ 720) :
    (orbitProfileWords (threeOrbitWeight (α := α) (β := β) (γ := γ) 3) 3 3).card ≤ 717520 := by
  exact card_threeOrbitProfileWords_le α β γ (fun n => [1,80,7680,717520][n]!) ha hb hc
    (by decide) (by decide +kernel)

end Erdos1160
