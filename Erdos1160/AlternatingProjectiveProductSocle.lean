module

public import Erdos1160.AlternatingProductSocleCount
public import Erdos1160.ProjectiveLinearTwoBinaryTail

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Radical-free groups with alternating and projective socle factors
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Nonabelian alternating simple groups and projective special linear groups of degree two. -/
def IsAlternatingOrProjectiveTwoFactor (H : FiniteGrp.{0}) : Prop :=
  ¬ IsMulCommutative H ∧ (IsAlternatingSimpleType H ∨ IsProjectiveLinearTwoType H)

private theorem alternating_or_projective_two_census (d : ℕ) :
    gWith IsAlternatingOrProjectiveTwoFactor d ≤ d ^ (2 * d.primeFactorsList.length - 4) := by
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![IsAlternatingSimpleType, IsProjectiveLinearTwoType]
  have hu := Higman.gWith_le_sum_of_order_cover X (n := d) (P := IsAlternatingOrProjectiveTwoFactor) (by
    rintro G _ ⟨_, ha | hp⟩
    · exact ⟨0, ha⟩
    · exact ⟨1, hp⟩)
  simp only [X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hu
  have ha := gWith_alternating_simple_type_le_one d
  by_cases hp : (classesWith IsProjectiveLinearTwoType d).Nonempty
  · obtain ⟨_, G, ⟨hG, htype⟩, rfl⟩ := hp
    have hlen := three_le_primeFactorsList_length_of_projective_linear_two_type htype
    rw [hG] at hlen
    have hd : 1 < d := (Nat.primeFactorsList_ne_nil d).mp (List.length_pos_iff.mp (by omega))
    have hpow := Nat.pow_le_pow_right (by omega : 0 < d) (by omega : 2 ≤ 2 * d.primeFactorsList.length - 4)
    have hfour : 4 ≤ d ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hd 2)
    have htwo := gWith_projective_linear_two_type_le_two d
    omega
  · have hz : gWith IsProjectiveLinearTwoType d = 0 := by
      change (classesWith IsProjectiveLinearTwoType d).ncard = 0
      rw [Set.not_nonempty_iff_eq_empty.mp hp, Set.ncard_empty]
    have hle : gWith IsAlternatingOrProjectiveTwoFactor d ≤ 1 := by omega
    cases d with
    | zero => simpa using hle
    | succ d => exact hle.trans (Nat.one_le_pow _ _ (by omega))

private def HasAlternatingOrProjectiveSocleProfile (G : FiniteGrp.{0}) : Prop :=
  ∃ k : ℕ, ∃ s : Fin (k + 1) → ℕ, HasProductSocleProfile IsAlternatingOrProjectiveTwoFactor s G

/-- The socle of an isomorphic radical-free model is a positive product of factors from the two families. -/
def HasAlternatingOrProjectiveProductSocle (E : FiniteGrp.{0}) : Prop :=
  ∃ G : FiniteGrp.{0}, Nonempty (E ≃* G) ∧
    ∃ k : ℕ, ∃ s : Fin (k + 1) → ℕ, HasProductSocleProfile IsAlternatingOrProjectiveTwoFactor s G

theorem hasAlternatingOrProjectiveProductSocle_mulEquiv_iff (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasAlternatingOrProjectiveProductSocle E ↔ HasAlternatingOrProjectiveProductSocle F := by
  constructor
  · rintro ⟨G, ⟨u⟩, h⟩
    exact ⟨G, ⟨e.symm.trans u⟩, h⟩
  · rintro ⟨G, ⟨u⟩, h⟩
    exact ⟨G, ⟨e.trans u⟩, h⟩

/-- Repeated factors, different field sizes, both families, and outer extensions share one polynomial census. -/
theorem gWith_alternating_or_projective_product_socle_le (d : ℕ) (hd : 0 < d) :
    gWith HasAlternatingOrProjectiveProductSocle d ≤ d ^ (2 * d.primeFactorsList.length) := by
  have hsub : classesWith HasAlternatingOrProjectiveProductSocle d ⊆
      classesWith HasAlternatingOrProjectiveSocleProfile d := by
    rintro _ ⟨E, ⟨hE, G, ⟨u⟩, h⟩, rfl⟩
    exact ⟨G, ⟨(Nat.card_congr u.toEquiv).symm.trans hE, h⟩, ((cls_eq_iff E G).mpr ⟨u⟩).symm⟩
  apply (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans
  by_cases h1 : d = 1
  · subst d
    have h : gWith HasAlternatingOrProjectiveSocleProfile 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite 1)
    simpa only [gWith, g_one, one_pow] using h
  apply gWith_le_of_simple_socle_type_census (by omega : 1 < d) (A := IsAlternatingOrProjectiveTwoFactor)
  · rintro H ⟨_, ha | hp⟩
    · exact isSimpleGroup_of_alternating_simple_type ha
    · exact isSimpleGroup_of_projective_linear_two_type hp
  · exact fun _ h => h.1
  · rintro H ⟨_, ha | hp⟩
    · exact card_outer_le_sq_of_alternating_simple_type ha
    · have hsize : Nat.card H ≤ Nat.card H ^ 2 := by
        simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.card_pos (α := H)) (by decide : 1 ≤ 2))
      exact (outer_bounds_of_projective_linear_two_type hp).1.trans hsize
  · exact alternating_or_projective_two_census
  · rintro G hG ⟨k, s, hprofile⟩
    obtain ⟨F, hF, hrad, ⟨e⟩⟩ := hprofile
    have hcard : Nat.card (socle G) = ∏ i, s i := by
      rw [Nat.card_congr e.toEquiv, Nat.card_pi]
      exact prod_congr rfl fun i _ => (hF i).1
    have hdiv : (∏ i, s i) ∣ d := hG ▸ hcard ▸ (socle G).card_subgroup_dvd_card
    refine ⟨k + 1, s, by omega, ?_, hdiv, F, hF, hrad, ⟨e⟩⟩
    intro i
    exact ⟨(hF i).1 ▸ Nat.card_pos, Nat.le_of_dvd hd ((dvd_prod_of_mem s (mem_univ i)).trans hdiv)⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_alternating_or_projective_product_socle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_alternating_or_projective_product_socle_le
