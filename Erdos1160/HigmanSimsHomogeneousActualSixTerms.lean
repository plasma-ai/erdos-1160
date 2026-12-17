module

public import Erdos1160.HigmanSimsActualGradedDefect
public import Erdos1160.HigmanSimsHomogeneousPropagation

meta import Lean.Elab.Tactic.Omega

/-!
# Reading the actual Sims Hall-Witt comparison in homogeneous layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {G H : Type*} [Group G] [Group H]
variable {L : ℕ → Type*} [∀ i, AddCommGroup (L i)]
variable {F : ℕ → Subgroup (G × H)} {ξ : ℕ}

/-- It suffices to read the two bracket legs of one oriented split. The
actual Hall-Witt theorem then gives the homogeneous cyclic identity. -/
theorem simsHomogeneousSixTerms_of_actual (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j))
    (e : ∀ m, 0 < m → simsWeightStrip G m (m + ξ) ≃* simsWeightStrip H m (m + ξ))
    (E : ∀ m, 0 < m → simsWeightStrip G m (m + ξ + 1) ≃* simsWeightStrip H m (m + ξ + 1))
    (he : ∀ m hm, F m = simsWeightMatchedAtCut (e m hm))
    (hE : ∀ m hm, simsWeightMatchedAtCut (E m hm) ≤ F m)
    (lift : ∀ i, 0 < i → L i → F i)
    (χ : ∀ m, 0 < m → F m →* Multiplicative (L (m + ξ)))
    (hχ : ∀ m hm (u : F m), (u : G × H) ∈ F (m + 1) → χ m hm u = 1)
    (B : SimsHomogeneousOperation L 0) (D : SimsHomogeneousOperation L ξ)
    (hread : ∀ (i j k m : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hm : 0 < m)
      (hdeg : i + j + k = m) (x : L i) (y : L j) (z : L k)
      (s : SimsHighRightSplit
        (simsFilteredCommutator hF hb hi hj le_rfl (lift i hi x) (lift j hj y))
        (E _ (Nat.add_pos_left hi j))),
      let f := simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk hm hdeg.ge
        (χ m hm) (hχ m hm) (lift k hk z)
      (f s.high).toAdd =
        simsHomogeneousCast L (congrArg (· + ξ) hdeg) (D (i + j) k (B i j x y) z) ∧
      (f s.right).toAdd =
        simsHomogeneousCast L (by omega : i + j + ξ + k + 0 = m + ξ)
          (B (i + j + ξ) k (D i j x y) z)) :
    SimsHomogeneousSixTerms B D := by
  intro i j k hi hj hk x y z
  let m := i + j + k
  have hm : 0 < m := Nat.add_pos_left (Nat.add_pos_left hi j) k
  have h₁ : i + j + k = m := rfl
  have h₂ : j + k + i = m := by dsimp [m]; omega
  have h₃ : k + i + j = m := by dsimp [m]; omega
  obtain ⟨u, v, w, hW⟩ := simsActualGradedDefect_sixTerms hF hb e E he hE hi hj hk
    (lift i hi x) (lift j hj y) (lift k hk z) (χ m hm) (hχ m hm)
  let α := simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk hm h₁.ge
    (χ m hm) (hχ m hm) (lift k hk z)
  let β := simsFilteredCharLeft hF hb (Nat.add_pos_left hj k) hi hm h₂.ge
    (χ m hm) (hχ m hm) (lift i hi x)
  let γ := simsFilteredCharLeft hF hb (Nat.add_pos_left hk i) hj hm h₃.ge
    (χ m hm) (hχ m hm) (lift j hj y)
  have hsum := congrArg Multiplicative.toAdd hW
  change ((α u.high).toAdd + (α u.right).toAdd) +
    ((β v.high).toAdd + (β v.right).toAdd) +
    ((γ w.high).toAdd + (γ w.right).toAdd) = 0 at hsum
  obtain ⟨hu, hu'⟩ := hread i j k m hi hj hk hm h₁ x y z u
  obtain ⟨hv, hv'⟩ := hread j k i m hj hk hi hm h₂ y z x v
  obtain ⟨hw, hw'⟩ := hread k i j m hk hi hj hm h₃ z x y w
  change (α u.high).toAdd = _ at hu
  change (α u.right).toAdd = _ at hu'
  change (β v.high).toAdd = _ at hv
  change (β v.right).toAdd = _ at hv'
  change (γ w.high).toAdd = _ at hw
  change (γ w.right).toAdd = _ at hw'
  rw [hu, hu', hv, hv', hw, hw'] at hsum
  exact hsum

end Erdos1160.Higman
