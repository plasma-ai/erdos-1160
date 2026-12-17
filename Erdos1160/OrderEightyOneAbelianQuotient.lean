module

public import Erdos1160.OrderEightyOneAbelianChart
public import Erdos1160.OrderEightyOneRankThree

/-!
# Groups of order eighty-one with an abelian quotient of order twenty-seven

The cyclic quotient contributes three charts and the mixed quotient contributes
twenty-seven. For the elementary abelian quotient there are twenty-seven charts
with commuting lifts and two hundred forty-three with a normalized commutator.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Parameters3 := Fin 3 × Fin 3 × Fin 3

private abbrev Parameters5 := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

private abbrev AbelianChartIndex := Fin 3 ⊕ (Parameters3 ⊕ (Parameters3 ⊕ Parameters5))

private def HasAbelianChart (i : AbelianChartIndex) (G : FiniteGrp.{0}) : Prop :=
  match i with
  | .inl a => Order81CentralChart G 27 1 1 a 0 0 0 0 0
  | .inr (.inl (a, b, d)) => Order81CentralChart G 9 3 1 a b 0 d 0 0
  | .inr (.inr (.inl (a, b, c))) => Order81CentralChart G 3 3 3 a b c 0 0 0
  | .inr (.inr (.inr (a, b, c, e, f))) => Order81CentralChart G 3 3 3 a b c 1 e f

private theorem mulEquiv_of_same_abelian_chart {G H : FiniteGrp.{0}} {m n p : ℕ}
    {a b c d e f : Fin 3} (hG : Order81CentralChart G m n p a b c d e f)
    (hH : Order81CentralChart H m n p a b c d e f) : Nonempty (G ≃* H) := by
  obtain ⟨x, y, w, z, hzc, hz, hx, hy, hw, hyx, hwx, hwy, hbij⟩ := hG
  obtain ⟨x', y', w', z', hzc', hz', hx', hy', hw', hyx', hwx', hwy', hbij'⟩ := hH
  exact orderEightyOne_mulEquiv_of_abelian_chart a b c d e f x y w z x' y' w' z'
    hzc (hz ▸ pow_orderOf_eq_one z) hx hy hw hyx hwx hwy hbij
    hzc' (hz' ▸ pow_orderOf_eq_one z') hx' hy' hw' hyx' hwx' hwy' hbij'

private theorem abelian_chart_iso (i : AbelianChartIndex) {G H : FiniteGrp.{0}}
    (hG : HasAbelianChart i G) (hH : HasAbelianChart i H) : Nonempty (G ≃* H) := by
  rcases i with a | ⟨a, b, d⟩ | ⟨a, b, c⟩ | ⟨a, b, c, e, f⟩ <;>
    exact mulEquiv_of_same_abelian_chart hG hH

/-- The normalized charts give at most 300 models for the abelian-quotient case. -/
theorem exists_orderEightyOneAbelianQuotientModels :
    ∃ model : Fin 300 → FiniteGrp.{0},
      ∀ (G : FiniteGrp.{0}) (K : Subgroup G) [K.Normal],
        Nat.card G = 81 → Nat.card K = 3 → K ≤ Subgroup.center G →
          (∀ a b : G ⧸ K, a * b = b * a) → ∃ i, Nonempty (G ≃* model i) := by
  classical
  have hindex : Nat.card AbelianChartIndex = 300 := by
    simp [Nat.card_eq_fintype_card, AbelianChartIndex, Parameters3, Parameters5]
  let e : AbelianChartIndex ≃ Fin 300 := (Finite.equivFin _).trans (finCongr hindex)
  let representative (i : AbelianChartIndex) :=
    if h : ∃ G : FiniteGrp.{0}, HasAbelianChart i G then h.choose else FiniteGrp.of PUnit
  refine ⟨fun j => representative (e.symm j), ?_⟩
  intro G K _ hG hK hcentral hab
  have hchart : ∃ i : AbelianChartIndex, HasAbelianChart i G := by
    rcases order81_abelian_quotient_chart_exists K hG hK hcentral hab with
      ⟨a, ha⟩ | ⟨a, b, d, hd⟩ | ⟨z, π, hz, hord, hπ, hker⟩
    · exact ⟨Sum.inl a, ha⟩
    · exact ⟨Sum.inr (Sum.inl (a, b, d)), hd⟩
    · rcases order81_elementary_quotient_chart_exists hG z π hz hord hπ hker with
        ⟨a, b, c, h⟩ | ⟨a, b, c, e, f, h⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl (a, b, c))), h⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr (a, b, c, e, f))), h⟩
  obtain ⟨i, hi⟩ := hchart
  have h : ∃ H : FiniteGrp.{0}, HasAbelianChart i H := ⟨G, hi⟩
  refine ⟨e i, ?_⟩
  have heq : representative (e.symm (e i)) = h.choose := by
    rw [e.symm_apply_apply]
    exact dite_eq_left h
  exact (congrArg (fun H : FiniteGrp.{0} => Nonempty (G ≃* H)) heq).mpr
    (abelian_chart_iso i hi h.choose_spec)

end Erdos1160

/--
info: 'Erdos1160.exists_orderEightyOneAbelianQuotientModels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_orderEightyOneAbelianQuotientModels
