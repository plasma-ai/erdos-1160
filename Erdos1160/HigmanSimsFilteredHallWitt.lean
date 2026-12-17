module

public import Mathlib.GroupTheory.Commutator.Basic

meta import Lean.Elab.Tactic.Omega

/-!
# Hall-Witt in a descending commutator filtration
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {P A : Type*} [Group P] [Group A]
variable {F : ℕ → Subgroup P}

/-- An actual commutator in the specified degree of a descending filtration. -/
def simsFilteredCommutator (hF : Antitone F)
    (hbracket : ∀ a b, 0 < a → 0 < b → ⁅F a, F b⁆ ≤ F (a + b))
    {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : m ≤ a + b) (u : F a) (v : F b) : F m :=
  ⟨⁅(u : P), (v : P)⁆, hF hm (hbracket a b ha hb (commutator_mem_commutator u.property v.property))⟩

private def leftMulOfNextDegree (hF : Antitone F) {b : ℕ}
    (v : F b) (z : F (b + 1)) : F b :=
  ⟨(z : P) * (v : P), (F b).mul_mem (hF (Nat.le_succ b) z.property) v.property⟩

private theorem simsFilteredCharacter_commutator_right_mul (hF : Antitone F)
    (hbracket : ∀ a b, 0 < a → 0 < b → ⁅F a, F b⁆ ≤ F (a + b)) {a b m : ℕ}
    (χ : F m →* A) (hχ : ∀ s : F m, (s : P) ∈ F (m + 1) → χ s = 1)
    (ha : 0 < a) (hb : 0 < b) (hm₀ : 0 < m) (hm : m ≤ a + b)
    (u : F a) (v : F b) (z : F (b + 1)) :
    χ (simsFilteredCommutator hF hbracket ha hb hm u (leftMulOfNextDegree hF v z)) =
      χ (simsFilteredCommutator hF hbracket ha hb hm u v) := by
  let c := simsFilteredCommutator hF hbracket ha hb hm u v
  let e₁ : F (m + 1) := simsFilteredCommutator hF hbracket ha (Nat.succ_pos b) (by omega) u z
  let e₂ : F (m + 1) := simsFilteredCommutator hF hbracket (Nat.succ_pos b) hm₀ (by omega) z c
  let lift : F (m + 1) →* F m := Subgroup.inclusion (hF (Nat.le_succ m))
  have h₁ : χ (lift e₁) = 1 := hχ _ e₁.property
  have h₂ : χ (lift e₂) = 1 := hχ _ e₂.property
  have he : simsFilteredCommutator hF hbracket ha hb hm u (leftMulOfNextDegree hF v z) =
      lift e₁ * (lift e₂ * c) := by
    apply Subtype.ext
    change ⁅(u : P), (z : P) * (v : P)⁆ =
      ⁅(u : P), (z : P)⁆ * (⁅(z : P), ⁅(u : P), (v : P)⁆⁆ * ⁅(u : P), (v : P)⁆)
    calc
      _ = ⁅(u : P), (z : P)⁆ * MulAut.conj (z : P) ⁅(u : P), (v : P)⁆ := by
        simp only [commutatorElement_mul_right_eq_mul_conj, MulAut.conj_apply, mul_assoc]
      _ = _ := by rw [conj_eq_commutatorElement_mul]
  rw [he, map_mul, map_mul, h₁, h₂, one_mul, one_mul]

/-- A character in degree `i+j+k` that kills the next degree sends the
three cyclic nested commutators to a product of one. -/
theorem simsFilteredCharacter_hallWitt (hF : Antitone F)
    (hbracket : ∀ a b, 0 < a → 0 < b → ⁅F a, F b⁆ ≤ F (a + b)) {i j k : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (x : F i) (y : F j) (z : F k)
    (χ : F (i + j + k) →* A)
    (hχ : ∀ s : F (i + j + k), (s : P) ∈ F (i + j + k + 1) → χ s = 1) :
    let xy := simsFilteredCommutator hF hbracket hi hj le_rfl x y
    let yz := simsFilteredCommutator hF hbracket hj hk le_rfl y z
    let zx := simsFilteredCommutator hF hbracket hk hi le_rfl z x
    χ (simsFilteredCommutator hF hbracket (by omega) hk le_rfl xy z) *
      χ (simsFilteredCommutator hF hbracket (by omega) hi (by omega) yz x) *
      χ (simsFilteredCommutator hF hbracket (by omega) hj (by omega) zx y) = 1 := by
  let xy := simsFilteredCommutator hF hbracket hi hj le_rfl x y
  let yz := simsFilteredCommutator hF hbracket hj hk le_rfl y z
  let zx := simsFilteredCommutator hF hbracket hk hi le_rfl z x
  let yzNext : F (k + 1) := simsFilteredCommutator hF hbracket hj hk (by omega) y z
  let zxNext : F (i + 1) := simsFilteredCommutator hF hbracket hk hi (by omega) z x
  let xyNext : F (j + 1) := simsFilteredCommutator hF hbracket hi hj (by omega) x y
  let m := i + j + k
  have hm : 0 < m := by
    dsimp only [m]
    omega
  have hij : 0 < i + j := by omega
  have hjk : 0 < j + k := by omega
  have hki : 0 < k + i := by omega
  have h₁ : m ≤ i + j + k := le_rfl
  have h₂ : m ≤ j + k + i := by
    dsimp only [m]
    omega
  have h₃ : m ≤ k + i + j := by
    dsimp only [m]
    omega
  have he : simsFilteredCommutator hF hbracket hij hk h₁ xy (leftMulOfNextDegree hF z yzNext) *
      simsFilteredCommutator hF hbracket hjk hi h₂ yz (leftMulOfNextDegree hF x zxNext) *
      simsFilteredCommutator hF hbracket hki hj h₃ zx (leftMulOfNextDegree hF y xyNext) = 1 := by
    apply Subtype.ext
    change ⁅⁅(x : P), (y : P)⁆, ⁅(y : P), (z : P)⁆ * (z : P)⁆ *
      ⁅⁅(y : P), (z : P)⁆, ⁅(z : P), (x : P)⁆ * (x : P)⁆ *
      ⁅⁅(z : P), (x : P)⁆, ⁅(x : P), (y : P)⁆ * (y : P)⁆ = 1
    have hconj (a b : P) : ⁅a, b⁆ * b = a * b * a⁻¹ := by
      rw [← conj_eq_commutatorElement_mul, MulAut.conj_apply]
    rw [hconj, hconj, hconj]
    exact commutatorElement_commutatorElement_conj_mul (x : P) (y : P) (z : P)
  have hxy := simsFilteredCharacter_commutator_right_mul hF hbracket χ hχ hij hk hm h₁ xy z yzNext
  have hyz := simsFilteredCharacter_commutator_right_mul hF hbracket χ hχ hjk hi hm h₂ yz x zxNext
  have hzx := simsFilteredCharacter_commutator_right_mul hF hbracket χ hχ hki hj hm h₃ zx y xyNext
  have h := congrArg χ he
  simp only [map_mul, map_one, hxy, hyz, hzx] at h
  exact h

end Erdos1160.Higman
