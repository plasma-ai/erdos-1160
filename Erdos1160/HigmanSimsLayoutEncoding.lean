module

public import Erdos1160.HigmanSimsActualWeightChart

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Hom.Set
import Mathlib.SetTheory.Cardinal.Finite

meta import Lean.Elab.Tactic.Omega

/-!
# Finite encodings of the ordered Sims chart layout
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {n k : ℕ}

private theorem SimsWeightChartLayout.range_locate (L : SimsWeightChartLayout n k) (j : ℕ) :
    Set.range (L.locate j) = {a | L.weight a = j} := by
  ext a
  constructor
  · rintro ⟨p, rfl⟩
    exact L.locate_weight j p
  · exact L.locate_of_weight

/-- The ordered marks at every layer are determined by the weight of each position. -/
theorem SimsWeightChartLayout.eq_of_weight_eq {L M : SimsWeightChartLayout n k}
    (hw : L.weight = M.weight) : L = M := by
  have hrange (j : ℕ) : Set.range (L.locate j) = Set.range (M.locate j) := by
    rw [L.range_locate, M.range_locate, hw]
  have hsize (j : ℕ) : L.layerSize j = M.layerSize j := by
    have hc := congrArg (fun s : Set (Fin n) => Nat.card s) (hrange j)
    simpa only [Nat.card_congr (Equiv.ofInjective _ (L.locate j).injective).symm,
      Nat.card_congr (Equiv.ofInjective _ (M.locate j).injective).symm, Nat.card_fin] using hc
  have hlocate {l m : ℕ} (f : Fin l ↪o Fin n) (g : Fin m ↪o Fin n)
      (h : l = m) (hr : Set.range f = Set.range g) : HEq f g := by
    subst m
    exact heq_of_eq (OrderEmbedding.eq_of_range_eq hr)
  have hlocate' (j : ℕ) : HEq (L.locate j) (M.locate j) :=
    hlocate _ _ (hsize j) (hrange j)
  clear hlocate
  cases L
  cases M
  cases hw
  have hm := funext hsize
  cases hm
  have h := funext fun j => eq_of_heq (hlocate' j)
  cases h
  rfl

/-- A bounded antitone weight function is encoded by the increasing positions
obtained by adding the weight deficit to each position. -/
def SimsWeightChartLayout.deficitPosition
    {c : ℕ} (L : SimsWeightChartLayout n k) :
    Fin n ↪o Fin (n + c) :=
  OrderEmbedding.ofStrictMono
    (fun p => ⟨p.val + (c - L.weight p), by have := p.isLt; omega⟩)
    (fun _ _ hp => Nat.add_lt_add_of_lt_of_le hp (Nat.sub_le_sub_left (L.antitone_weight hp.le) _))

/-- The increasing positions determine a subset of size equal to the number of marks. -/
def simsWeightChartLayoutCode (c : ℕ) :
    {L : SimsWeightChartLayout n k // ∀ p, L.weight p ≤ c} ↪
      {s : Finset (Fin (n + c)) // s.card = n} where
  toFun L := ⟨Finset.univ.map (L.val.deficitPosition (c := c)).toEmbedding, by simp⟩
  inj' := by
    intro L M h
    have he : L.val.deficitPosition (c := c) = M.val.deficitPosition (c := c) := by
      apply OrderEmbedding.eq_of_range_eq
      have h' := congrArg (fun s : {s : Finset (Fin (n + c)) // s.card = n} =>
        (s.val : Set (Fin (n + c)))) h
      simpa [Finset.map_eq_image] using h'
    refine Subtype.ext (SimsWeightChartLayout.eq_of_weight_eq (funext fun p => ?_))
    have hp := congrArg (fun f : Fin n ↪o Fin (n + c) => (f p).val) he
    change p.val + (c - L.val.weight p) = p.val + (c - M.val.weight p) at hp
    have hL := L.property p
    have hM := M.property p
    omega

instance (c : ℕ) : Finite {L : SimsWeightChartLayout n k // ∀ p, L.weight p ≤ c} :=
  Finite.of_injective (simsWeightChartLayoutCode c) (simsWeightChartLayoutCode c).injective

theorem card_simsWeightChartLayouts_le_choose (c : ℕ) :
    Nat.card {L : SimsWeightChartLayout n k // ∀ p, L.weight p ≤ c} ≤ (n + c).choose n :=
  (Nat.card_le_card_of_injective _ (simsWeightChartLayoutCode c).injective).trans_eq
    (by rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin])

/-- A weight cutoff leaves at most one bit per mark and one bit per possible layer
for the layout. -/
theorem card_simsWeightChartLayouts_le (c : ℕ) :
    Nat.card {L : SimsWeightChartLayout n k // ∀ p, L.weight p ≤ c} ≤ 2 ^ (n + c) :=
  (card_simsWeightChartLayouts_le_choose c).trans (Nat.choose_le_two_pow _ _)

end Erdos1160.Higman
