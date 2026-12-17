module

public import Erdos1160.HigmanSimsMatchedSameCut
public import Erdos1160.HigmanSimsStoredMatchedBracket

import Mathlib.Tactic.Group

meta import Lean.Elab.Tactic.Omega

/-!
# Strong second-strip membership from charged core rows
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- A word common to the two actual marked images gives membership
in the matched group at that cut. -/
theorem simsWeightMatchedAtCut_mem_of_commonWord {n i c : ℕ}
    (e : simsWeightStrip G i c ≃* simsWeightStrip H i c)
    (x : Fin n → simsWeightSubgroup G i) (y : Fin n → simsWeightSubgroup H i)
    (he : ∀ p, e (simsWeightStripMap G i c (x p)) = simsWeightStripMap H i c (y p))
    {z : G × H} (hz₀ : z.1 ∈ simsWeightSubgroup G i) (hz₁ : z.2 ∈ simsWeightSubgroup H i)
    (w : List (Fin n × ℕ))
    (h₀ : simsWeightProjection G c z.1 = evalPowerWord (fun p => simsWeightProjection G c (x p)) w)
    (h₁ : simsWeightProjection H c z.2 = evalPowerWord (fun p => simsWeightProjection H c (y p)) w) :
    z ∈ simsWeightMatchedAtCut e := by
  let a := evalPowerWord (simsWeightStripMap G i c ∘ x) w
  refine mem_simsMatchedPairs.mpr ⟨⟨hz₀, hz₁⟩, a, ?_, ?_⟩
  · change (simsWeightStrip G i c).subtype a = simsWeightProjection G c z.1
    rw [h₀]
    exact map_evalPowerWord (simsWeightStrip G i c).subtype (simsWeightStripMap G i c ∘ x) w
  · change (simsWeightStrip H i c).subtype (e.toMonoidHom a) = simsWeightProjection H c z.2
    rw [h₁]
    have hm : e.toMonoidHom ∘ (simsWeightStripMap G i c ∘ x) = simsWeightStripMap H i c ∘ y :=
      funext he
    change (simsWeightStrip H i c).subtype
      (e.toMonoidHom (evalPowerWord (simsWeightStripMap G i c ∘ x) w)) = _
    rw [map_evalPowerWord, hm]
    exact map_evalPowerWord (simsWeightStrip H i c).subtype (simsWeightStripMap H i c ∘ y) w

/-- Extending a bracket row prefix by one excess requires only the digits
of its new exact weight. -/
def SimsStoredBracketRow.extendExcess {n ρ ξ : ℕ} {x : Fin n → G} {y : Fin n → H}
    {weight : Fin n → ℕ} {ord : List (Fin n)} {u v : G × H}
    (row : SimsStoredBracketRow x y weight ord ρ ξ u v)
    (hc : ∀ p, weight p = ρ + ξ → row.coeff₀ p = row.coeff₁ p) :
    SimsStoredBracketRow x y weight ord ρ (ξ + 1) u v where
  coeff₀ := row.coeff₀
  coeff₁ := row.coeff₁
  realizes₀ := row.realizes₀
  realizes₁ := row.realizes₁
  below := row.below
  prefix_eq := by
    intro p hp he
    by_cases h : weight p - ρ < ξ
    · exact row.prefix_eq p hp h
    · exact hc p (by omega)

/-- The extra core-row charge extends its prefix from excess `ξ` to
`ξ+1` and gives the raw paired core commutator in the strong second strip. -/
theorem simsStrongSecond_coreBracket_mem_of_storedRow [Finite G] [Finite H]
    {n ξ : ℕ} (e : simsWeightStrip G 2 (3 + ξ) ≃* simsWeightStrip H 2 (3 + ξ))
    (x : Fin n → simsWeightSubgroup G 2) (y : Fin n → simsWeightSubgroup H 2)
    (he : ∀ p, e (simsWeightStripMap G 2 (3 + ξ) (x p)) = simsWeightStripMap H 2 (3 + ξ) (y p))
    (P : Subgroup (G × H)) (hP : ⁅simsWeightMatchedAtCut e, P⁆ ≤ simsWeightMatchedAtCut e)
    (weight : Fin n → ℕ) (ord : List (Fin n))
    (hx : ∀ p, (x p : G) ∈ simsWeightSubgroup G (weight p))
    (hy : ∀ p, (y p : H) ∈ simsWeightSubgroup H (weight p))
    {u v : G × H} (hu : u ∈ P) (hv : v ∈ P)
    (row : SimsStoredBracketRowInEitherOrder (fun p => (x p : G)) (fun p => (y p : H)) weight
      ord 2 (ξ + 1) u v) :
    ⁅u, v⁆ ∈ simsWeightMatchedAtCut e := by
  let c := 3 + ξ
  have hcut : c ≤ 2 + (ξ + 1) := ((Nat.succ_add 2 ξ).trans (Nat.add_succ 2 ξ).symm).le
  have h₀ (p : Fin n) (hp : c ≤ weight p) : simsWeightProjection G c (x p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (simsWeightSubgroup_antitone hp (hx p))
  have h₁ (p : Fin n) (hp : c ≤ weight p) : simsWeightProjection H c (y p) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (simsWeightSubgroup_antitone hp (hy p))
  obtain ⟨w, hw₀, hw₁⟩ := row.projected (simsWeightProjection G c) (simsWeightProjection H c) hcut h₀ h₁
  have hm₀ : inverseFirstCommutator u.1 v.1 ∈ simsWeightSubgroup G 2 :=
    simsWeightCommutator_mem (by decide : 0 < 1) (by decide : 0 < 1) le_rfl (mem_top _) (mem_top _)
  have hm₁ : inverseFirstCommutator u.2 v.2 ∈ simsWeightSubgroup H 2 :=
    simsWeightCommutator_mem (by decide : 0 < 1) (by decide : 0 < 1) le_rfl (mem_top _) (mem_top _)
  have hpair : inverseFirstCommutator u v ∈ simsWeightMatchedAtCut e :=
    simsWeightMatchedAtCut_mem_of_commonWord e x y he hm₀ hm₁ w hw₀ hw₁
  have hn : u * v ∈ normalizer (simsWeightMatchedAtCut e : Set (G × H)) :=
    le_normalizer_iff_commutator_le_left.mpr hP (P.mul_mem hu hv)
  have hmem := (mem_normalizer_iff.mp hn _).mp hpair
  have hraw : (u * v) * inverseFirstCommutator u v * (u * v)⁻¹ = ⁅u, v⁆ := by
    simp only [inverseFirstCommutator, commutatorElement_def]
    group
  rwa [hraw] at hmem

end Erdos1160.Higman
