module

public import Erdos1160.HigmanSimsFilteredHallWitt

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {P A : Type*} [Group P] [CommGroup A] {F : ℕ → Subgroup P}

/-- Evaluating the commutator with a fixed homogeneous right input is a
homomorphism on the whole first filtered subgroup. -/
def simsFilteredCharLeft (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)) {i j m : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hm : 0 < m) (hs : m ≤ i + j)
    (χ : F m →* A) (hχ : ∀ u : F m, (u : P) ∈ F (m + 1) → χ u = 1) (z : F j) :
    F i →* A where
  toFun u := χ (simsFilteredCommutator hF hb hi hj hs u z)
  map_one' := by
    have he : simsFilteredCommutator hF hb hi hj hs (1 : F i) z = 1 :=
      Subtype.ext (commutatorElement_one_left _)
    rw [he, map_one]
  map_mul' u v := by
    let C (w : F i) := simsFilteredCommutator hF hb hi hj hs w z
    let e := simsFilteredCommutator hF hb hi hm (show m + 1 ≤ i + m from by omega) u (C v)
    let err : F m := Subgroup.inclusion (hF (Nat.le_succ m)) e
    have hkill : χ err = 1 := hχ err e.property
    have hex : C (u * v) = err * C v * C u := by
      apply Subtype.ext
      change ⁅(u : P) * (v : P), (z : P)⁆ =
        ⁅(u : P), ⁅(v : P), (z : P)⁆⁆ * ⁅(v : P), (z : P)⁆ * ⁅(u : P), (z : P)⁆
      rw [commutatorElement_mul_left_eq_conj_mul, ← conj_eq_commutatorElement_mul, MulAut.conj_apply]
    change χ (C (u * v)) = χ (C u) * χ (C v)
    rw [hex, map_mul, map_mul, hkill, one_mul, mul_comm]

/-- The evaluated commutator factors through one full step of the first
filtration whenever the target is the sum of the source degrees. -/
theorem simsFilteredCharLeft_kills_next (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (χ : F (i + j) →* A)
    (hχ : ∀ u : F (i + j), (u : P) ∈ F (i + j + 1) → χ u = 1) (z : F j)
    (u : F i) (hu : (u : P) ∈ F (i + 1)) :
    simsFilteredCharLeft hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ z u = 1 := by
  apply hχ
  exact hF (by omega : i + j + 1 ≤ (i + 1) + j)
    (hb (i + 1) j (Nat.succ_pos i) hj (commutator_mem_commutator hu z.property))

/-- The right input is multiplicative as well. The inverse occurs
because the swapped group commutator is the inverse. -/
def simsFilteredCharRight (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)) {i j m : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hm : 0 < m) (hs : m ≤ i + j)
    (χ : F m →* A) (hχ : ∀ u : F m, (u : P) ∈ F (m + 1) → χ u = 1) (x : F i) :
    F j →* A :=
  (simsFilteredCharLeft hF hb hj hi hm (by omega) χ hχ x)⁻¹

theorem simsFilteredCharRight_apply (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)) {i j m : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hm : 0 < m) (hs : m ≤ i + j)
    (χ : F m →* A) (hχ : ∀ u : F m, (u : P) ∈ F (m + 1) → χ u = 1) (x : F i) (y : F j) :
    simsFilteredCharRight hF hb hi hj hm hs χ hχ x y =
      χ (simsFilteredCommutator hF hb hi hj hs x y) := by
  let v := simsFilteredCommutator hF hb hj hi (show m ≤ j + i from by omega) y x
  change (χ v)⁻¹ = _
  rw [← map_inv]
  exact congrArg χ (Subtype.ext (commutatorElement_inv (y : P) (x : P)))

/-- The raw and inverse-first bracket have the same value under the
homogeneous character on matched pairs. This statement makes no claim
that the corresponding individual high-cut group elements agree. -/
theorem simsFilteredChar_inverseFirst (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (χ : F (i + j) →* A)
    (hχ : ∀ u : F (i + j), (u : P) ∈ F (i + j + 1) → χ u = 1) (x : F i) (y : F j) :
    χ (simsFilteredCommutator hF hb hi hj le_rfl x⁻¹ y⁻¹) =
      χ (simsFilteredCommutator hF hb hi hj le_rfl x y) := by
  let f := simsFilteredCharLeft hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ y⁻¹
  let g := simsFilteredCharRight hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ x
  have hg := simsFilteredCharRight_apply hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ x
  change f x⁻¹ = _
  rw [map_inv]
  change (χ (simsFilteredCommutator hF hb hi hj le_rfl x y⁻¹))⁻¹ = _
  rw [← hg y⁻¹, map_inv, inv_inv, hg y]

/-- The actual graded commutator read is insensitive to changing either
input by one step of the matched filtration. -/
theorem simsFilteredChar_bracket_congr (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (χ : F (i + j) →* A)
    (hχ : ∀ u : F (i + j), (u : P) ∈ F (i + j + 1) → χ u = 1)
    (x x' : F i) (y y' : F j)
    (hx : (x : P) / (x' : P) ∈ F (i + 1)) (hy : (y : P) / (y' : P) ∈ F (j + 1)) :
    χ (simsFilteredCommutator hF hb hi hj le_rfl x y) =
      χ (simsFilteredCommutator hF hb hi hj le_rfl x' y') := by
  let f := simsFilteredCharLeft hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ y
  let g := simsFilteredCharRight hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ x'
  have hleft : f (x / x') = 1 := simsFilteredCharLeft_kills_next hF hb hi hj χ hχ y (x / x') hx
  have hright : g (y / y') = 1 := by
    rw [show g (y / y') = _ from simsFilteredCharRight_apply hF hb hi hj
      (Nat.add_pos_left hi j) le_rfl χ hχ x' (y / y')]
    apply hχ
    exact hF (by omega : i + j + 1 ≤ i + (j + 1))
      (hb i (j + 1) hi (Nat.succ_pos j) (commutator_mem_commutator x'.property hy))
  rw [map_div, div_eq_one] at hleft hright
  have gy := simsFilteredCharRight_apply hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ x'
  exact hleft.trans ((gy y).symm.trans (hright.trans (gy y')))

/-- Hall-Witt on three actual lifts, after splitting each inner
commutator into its high matched lift and its right-only residual.
For a matched product filtration the three residual terms evaluate
to the three ordinary shifted adjoint actions. -/
theorem simsFilteredChar_sixTerms (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)) {i j k : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (x : F i) (y : F j) (z : F k)
    (χ : F (i + j + k) →* A)
    (hχ : ∀ u : F (i + j + k), (u : P) ∈ F (i + j + k + 1) → χ u = 1)
    (a a' : F (i + j)) (b b' : F (j + k)) (c c' : F (k + i))
    (ha : simsFilteredCommutator hF hb hi hj le_rfl x y = a * a')
    (hb' : simsFilteredCommutator hF hb hj hk le_rfl y z = b * b')
    (hc : simsFilteredCommutator hF hb hk hi le_rfl z x = c * c') :
    let α := simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk (by omega) le_rfl χ hχ z
    let β := simsFilteredCharLeft hF hb (Nat.add_pos_left hj k) hi (by omega) (by omega) χ hχ x
    let γ := simsFilteredCharLeft hF hb (Nat.add_pos_left hk i) hj (by omega) (by omega) χ hχ y
    (α a * α a') * (β b * β b') * (γ c * γ c') = 1 := by
  intro α β γ
  have hw := simsFilteredCharacter_hallWitt hF hb hi hj hk x y z χ hχ
  change α (simsFilteredCommutator hF hb hi hj le_rfl x y) *
    β (simsFilteredCommutator hF hb hj hk le_rfl y z) *
    γ (simsFilteredCommutator hF hb hk hi le_rfl z x) = 1 at hw
  simpa only [ha, hb', hc, map_mul] using hw

end Erdos1160.Higman
