module

public import Erdos1160.HigmanSimsGradedDefectSplitting
public import Erdos1160.HigmanSimsGradedDefectHallWitt

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
variable {F : ℕ → Subgroup (G × H)} {ξ : ℕ}

/-- A low pair written in the actual ambient product. The first factor is
matched one cut higher and the second is a tail supported on the right. -/
structure SimsHighRightSplit {m : ℕ} (u : F m) (E : simsWeightStrip G m (m + ξ + 1) ≃*
    simsWeightStrip H m (m + ξ + 1)) where
  high : F m
  high_mem : (high : G × H) ∈ simsWeightMatchedAtCut E
  tail : simsWeightSubgroup H (m + ξ)
  right : F m
  right_eq : (right : G × H) = (1, (tail : H))
  reconstruct : u = high * right

theorem exists_simsHighRightSplit {m : ℕ} (u : F m)
    (e : simsWeightStrip G m (m + ξ) ≃* simsWeightStrip H m (m + ξ))
    (E : simsWeightStrip G m (m + ξ + 1) ≃* simsWeightStrip H m (m + ξ + 1))
    (hF : F m = simsWeightMatchedAtCut e) (hsub : simsWeightMatchedAtCut E ≤ F m) :
    Nonempty (SimsHighRightSplit u E) := by
  let v : simsWeightMatchedAtCut e := ⟨u, by rw [← hF]; exact u.property⟩
  have hsub' : simsWeightMatchedAtCut E ≤ simsWeightMatchedAtCut e := hF ▸ hsub
  obtain ⟨w, t, _, he⟩ := simsMatched_exists_high_mul_rightOnly (Nat.le_add_right m ξ) e E hsub' v
  have ht : ((1 : G), (t : H)) ∈ F m := by
    rw [hF]
    exact (simsMatched_rightOnly_iff (Nat.le_add_right m ξ) e t).mpr t.property
  exact ⟨⟨⟨w, hsub w.property⟩, w.property, t, ⟨(1, t), ht⟩, rfl, Subtype.ext he⟩⟩

/-- Two right-only errors have zero surviving bracket when the excess is
positive. This is exactly where first-order linearization uses positivity. -/
theorem simsMatched_rightOnly_bracket_next {i j ξ : ℕ} (hi : 0 < i) (hj : 0 < j) (hξ : 0 < ξ)
    (e : simsWeightStrip G (i + j + 1) (i + j + 1 + ξ) ≃*
      simsWeightStrip H (i + j + 1) (i + j + 1 + ξ))
    (a : simsWeightSubgroup H (i + ξ)) (b : simsWeightSubgroup H (j + ξ)) :
    ⁅((1 : G), (a : H)), ((1 : G), (b : H))⁆ ∈ simsWeightMatchedAtCut e := by
  have he : ⁅((1 : G), (a : H)), ((1 : G), (b : H))⁆ = ((1 : G), ⁅(a : H), (b : H)⁆) :=
    Prod.ext (commutatorElement_one_left _) rfl
  rw [he]
  exact (simsMatched_rightOnly_iff (Nat.le_add_right (i + j + 1) ξ) e _).mpr
    (simsWeightCommutator_mem (by omega) (by omega) (by omega) a.property b.property)

/-- For arbitrary homogeneous input splits, the normalized term and the
two cross terms give the full bracket character if the right/right term
vanishes in the next degree. -/
theorem simsActualGradedDefect_threeTerms (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j))
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (x : F i) (y : F j) (χ : F (i + j) →* A)
    (hχ : ∀ v : F (i + j), (v : G × H) ∈ F (i + j + 1) → χ v = 1)
    {E : simsWeightStrip G i (i + ξ + 1) ≃* simsWeightStrip H i (i + ξ + 1)}
    {E' : simsWeightStrip G j (j + ξ + 1) ≃* simsWeightStrip H j (j + ξ + 1)}
    (u : SimsHighRightSplit x E) (v : SimsHighRightSplit y E')
    (hξ : 0 < ξ)
    (eNext : simsWeightStrip G (i + j + 1) (i + j + 1 + ξ) ≃*
      simsWeightStrip H (i + j + 1) (i + j + 1 + ξ))
    (he : F (i + j + 1) = simsWeightMatchedAtCut eNext) :
    let C (a : F i) (b : F j) := χ (simsFilteredCommutator hF hb hi hj le_rfl a b)
    C x y = C u.high v.high * C u.high v.right * C u.right v.high := by
  intro C
  have right_mul (a : F i) : C a y = C a v.high * C a v.right := by
    let g := simsFilteredCharRight hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ a
    have hg (b : F j) : g b = C a b := simsFilteredCharRight_apply hF hb hi hj _ le_rfl χ hχ a b
    calc
      C a y = g y := (hg y).symm
      _ = g v.high * g v.right := (congrArg g v.reconstruct).trans (map_mul g _ _)
      _ = _ := congrArg₂ (· * ·) (hg _) (hg _)
  have left_mul : C x y = C u.high y * C u.right y := by
    let f := simsFilteredCharLeft hF hb hi hj (Nat.add_pos_left hi j) le_rfl χ hχ y
    change f x = f u.high * f u.right
    exact (congrArg f u.reconstruct).trans (map_mul f _ _)
  have hzero : C u.right v.right = 1 := by
    apply hχ
    change ⁅(u.right : G × H), (v.right : G × H)⁆ ∈ F (i + j + 1)
    rw [u.right_eq, v.right_eq, he]
    exact simsMatched_rightOnly_bracket_next hi hj hξ eNext u.tail v.tail
  rw [left_mul, right_mul, right_mul, hzero, mul_one]

/-- For every homogeneous triple of actual matched representatives,
the three normalized bracket terms and the three right-only terms
satisfy the adjoint cocycle identity in multiplicative form. -/
theorem simsActualGradedDefect_sixTerms (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j))
    (e : ∀ m, 0 < m → simsWeightStrip G m (m + ξ) ≃* simsWeightStrip H m (m + ξ))
    (E : ∀ m, 0 < m → simsWeightStrip G m (m + ξ + 1) ≃* simsWeightStrip H m (m + ξ + 1))
    (he : ∀ m hm, F m = simsWeightMatchedAtCut (e m hm))
    (hE : ∀ m hm, simsWeightMatchedAtCut (E m hm) ≤ F m)
    {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (x : F i) (y : F j) (z : F k) (χ : F (i + j + k) →* A)
    (hχ : ∀ t : F (i + j + k), (t : G × H) ∈ F (i + j + k + 1) → χ t = 1) :
    let xy := simsFilteredCommutator hF hb hi hj le_rfl x y
    let yz := simsFilteredCommutator hF hb hj hk le_rfl y z
    let zx := simsFilteredCommutator hF hb hk hi le_rfl z x
    let α := simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk (by omega) le_rfl χ hχ z
    let β := simsFilteredCharLeft hF hb (Nat.add_pos_left hj k) hi (by omega) (by omega) χ hχ x
    let γ := simsFilteredCharLeft hF hb (Nat.add_pos_left hk i) hj (by omega) (by omega) χ hχ y
    ∃ (u : SimsHighRightSplit xy (E _ (Nat.add_pos_left hi j)))
      (v : SimsHighRightSplit yz (E _ (Nat.add_pos_left hj k)))
      (w : SimsHighRightSplit zx (E _ (Nat.add_pos_left hk i))),
      (α u.high * α u.right) * (β v.high * β v.right) * (γ w.high * γ w.right) = 1 := by
  intro xy yz zx α β γ
  obtain ⟨u⟩ := exists_simsHighRightSplit xy (e _ (Nat.add_pos_left hi j)) (E _ (Nat.add_pos_left hi j))
    (he _ _) (hE _ _)
  obtain ⟨v⟩ := exists_simsHighRightSplit yz (e _ (Nat.add_pos_left hj k)) (E _ (Nat.add_pos_left hj k))
    (he _ _) (hE _ _)
  obtain ⟨w⟩ := exists_simsHighRightSplit zx (e _ (Nat.add_pos_left hk i)) (E _ (Nat.add_pos_left hk i))
    (he _ _) (hE _ _)
  exact ⟨u, v, w, simsFilteredChar_sixTerms hF hb hi hj hk x y z χ hχ
    u.high u.right v.high v.right w.high w.right u.reconstruct v.reconstruct w.reconstruct⟩

end Erdos1160.Higman
