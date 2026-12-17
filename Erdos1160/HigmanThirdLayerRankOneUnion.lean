module

public import Erdos1160.HigmanThirdLayerRankOneCount

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- A pointwise cover of groups of a fixed order gives a bound on their classes. -/
theorem gWith_le_of_order_cover {P Q : FiniteGrp.{0} → Prop} {n : ℕ}
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → Q G) : gWith P n ≤ gWith Q n := by
  apply Set.ncard_le_ncard _ (classesWith_finite Q n)
  rintro _ ⟨G, ⟨hG, hp⟩, he⟩
  exact ⟨G, ⟨hG, hcover G hG hp⟩, he⟩

/-- The sum of class counts for a finite family bounds every class count it covers. -/
theorem gWith_le_sum_of_order_cover {I : Type*} [Fintype I] {P : FiniteGrp.{0} → Prop}
    (Q : I → FiniteGrp.{0} → Prop) {n : ℕ}
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → ∃ i, Q i G) :
    gWith P n ≤ ∑ i, gWith (Q i) n := by
  classical
  let X := classesWith P n
  let Y (i : I) := classesWith (Q i) n
  have hm (x : X) : ∃ i, x.val ∈ Y i := by
    obtain ⟨G, ⟨hG, hp⟩, he⟩ := x.property
    obtain ⟨i, hi⟩ := hcover G hG hp
    exact ⟨i, G, ⟨hG, hi⟩, he⟩
  let code (x : X) : Σ i : I, Y i := ⟨(hm x).choose, x.val, (hm x).choose_spec⟩
  have hc : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Σ i : I, Y i => p.2.val) h)
  let : ∀ i, Finite (Y i) := fun _ => classesWith_finite _ _
  exact (Nat.card_le_card_of_injective code hc).trans_eq Nat.card_sigma

/-- Count a family covered by rank-one charts with any allowed alternating form. -/
theorem gWith_rankOneThirdLayerCharts_le_of_cover {k : ℕ} (d : ℕ) (hk : 1 ≤ k)
    {P : FiniteGrp.{0} → Prop}
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ ((k + 1) + (d + 1)) → P G →
      ∃ t : ℕ, 2 * t ≤ d ∧ HasRankOneThirdLayerChart (d + 1) hk t G) :
    gWith P (2 ^ ((k + 1) + (d + 1))) ≤
      (d + 1) * 2 ^ k * 2 ^ ((k + 1) * (d + 1) * (d + 2) / 2 - 2 * d.choose 2) := by
  let n := 2 ^ ((k + 1) + (d + 1))
  let Q (t : Fin (d + 1)) := HasRankOneThirdLayerChart (d + 1) hk t.val
  let B := 2 ^ k * 2 ^ ((k + 1) * (d + 1) * (d + 2) / 2 - 2 * d.choose 2)
  calc
    _ ≤ ∑ t, gWith (Q t) n := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG hp
      obtain ⟨t, ht, hchart⟩ := hcover G hG hp
      exact ⟨⟨t, by omega⟩, hchart⟩
    _ ≤ ∑ _t : Fin (d + 1), B := Finset.sum_le_sum fun t _ =>
      gWith_rankOneThirdLayerChart_le (d := d + 1) hk t.val
    _ = _ := by simp [B, mul_assoc]

/-- All alternating forms together cost at most one factor of `d + 1`. -/
theorem gWith_rankOneThirdLayerCharts_le {k : ℕ} (d : ℕ) (hk : 1 ≤ k) :
    gWith (fun G => ∃ t : ℕ, 2 * t ≤ d ∧ HasRankOneThirdLayerChart (d + 1) hk t G)
      (2 ^ ((k + 1) + (d + 1))) ≤
      (d + 1) * 2 ^ k * 2 ^ ((k + 1) * (d + 1) * (d + 2) / 2 - 2 * d.choose 2) :=
  gWith_rankOneThirdLayerCharts_le_of_cover d hk fun _ _ h => h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThirdLayerCharts_le_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThirdLayerCharts_le_of_cover
