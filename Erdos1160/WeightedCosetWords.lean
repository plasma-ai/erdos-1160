module

public import Erdos1160.Order7800FiveOrbitModels
import Mathlib.Data.Fin.Tuple.Basic

/-! # Ordered coset models with prescribed total degree -/

@[expose] public section

namespace Erdos1160.WeightedCosets

universe u

/-- The alphabet at position j records orbits of weight j + 1. -/
def Word (I : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => (j : Fin (n + 1)) × (I j × Word I (n - j.val))
termination_by n => n

def weights {I : ℕ → Type u} (l : List ((j : ℕ) × I j)) : ℕ :=
  (l.map (fun a => a.1 + 1)).sum

def decode {I : ℕ → Type u} (n : ℕ) (v : Word I n) : List ((j : ℕ) × I j) :=
  match n with
  | 0 => []
  | n + 1 =>
    let t : (j : Fin (n+1)) × (I j × Word I (n-j.val)) := cast (Word.eq_2 I n) v
    ⟨t.1, t.2.1⟩ :: decode (n-t.1.val) t.2.2
termination_by n

private theorem decode_cast {I : ℕ → Type u} {m n : ℕ} (h : m = n) (v : Word I n) :
    decode m (cast (congrArg (Word I) h.symm) v) = decode n v := by subst m; rfl

theorem realize {I : ℕ → Type u} (l : List ((j : ℕ) × I j)) :
    ∃ v : Word I (weights l), decode _ v = l := by
  induction l with
  | nil => exact ⟨Word.eq_1 I ▸ PUnit.unit, by change decode 0 _ = []; rw [decode]⟩
  | cons a l ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨j,a⟩ := a
    have hsum : weights (⟨j,a⟩ :: l) = (j + weights l) + 1 := by
      simp [weights]; omega
    rw [hsum]
    let i : Fin (j + weights l + 1) := ⟨j,by omega⟩
    have he : j + weights l - i.val = weights l := by dsimp [i]; omega
    let t : (k : Fin (j + weights l + 1)) × (I k × Word I (j + weights l - k.val)) :=
      ⟨i,a,cast (congrArg (Word I) he.symm) v⟩
    refine ⟨cast (Word.eq_2 I (j + weights l)).symm t, ?_⟩
    rw [decode]
    have hpack : cast (Word.eq_2 I (j + weights l)) (cast (Word.eq_2 I (j + weights l)).symm t) = t := by simp
    rw [hpack]
    change _ :: decode _ (cast (congrArg (Word I) he.symm) v) = _
    rw [decode_cast he v, hv]

theorem finite_word (I : ℕ → Type u) [∀ j, Finite (I j)] (n : ℕ) : Finite (Word I n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [Word.eq_1]; infer_instance
    | succ n =>
      let (j : Fin (n+1)) : Finite (Word I (n-j.val)) := ih _ (by omega)
      rw [Word.eq_2]; infer_instance

noncomputable def cost (alphabet : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ j : Fin (n+1), alphabet j * cost alphabet (n-j.val)
termination_by n => n

theorem card_word_le (I : ℕ → Type u) [∀ j, Finite (I j)]
    (alphabet : ℕ → ℕ) (h : ∀ j, Nat.card (I j) ≤ alphabet j) (n : ℕ) :
    Nat.card (Word I n) ≤ cost alphabet n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [Word.eq_1, cost]; simp
    | succ n =>
      let (j : Fin (n+1)) : Finite (Word I (n-j.val)) := finite_word I _
      rw [Word.eq_2, Nat.card_sigma, cost]
      apply Finset.sum_le_sum
      intro j _
      rw [Nat.card_prod]
      exact Nat.mul_le_mul (h _) (ih _ (by omega))

end Erdos1160.WeightedCosets
