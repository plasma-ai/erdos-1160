module

public import Erdos1160.HigmanSimsRealizedCurrentFiber

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsCurrentWitness

variable {R : Type*} [Group R] [Group.IsNilpotent R] {n s ξ : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}
variable {W V : SimsCurrentWitness P Z ξ}

/-- Exact rows at a weight-one pair with a core endpoint. -/
theorem first_eq_of_first (hi : W.inside.1 = V.inside.1) {i j : Fin (L.layerSize 1)} (hij : i < j)
    (hc : i ∈ Set.range P.core.toEmbedding ∨ j ∈ Set.range P.core.toEmbedding) (t : Fin n)
    (ht : L.weight t = 2 + ξ) :
    W.chart.bracket (L.locate 1 i) (L.locate 1 j) t = V.chart.bracket (L.locate 1 i) (L.locate 1 j) t := by
  let p : SimsFirstPairWithCoreEndpoint P.core := ⟨⟨(i,j), hij⟩, hc⟩
  by_cases hp : p ∈ Set.range P.secondSite
  · obtain ⟨k, hk⟩ := hp
    have h₁ : P.core (P.a k) = i := congrArg (fun x : SimsFirstPairWithCoreEndpoint P.core => x.val.val.1) hk
    have h₂ : P.core (P.b k) = j := congrArg (fun x : SimsFirstPairWithCoreEndpoint P.core => x.val.val.2) hk
    rw [← h₁, ← h₂]
    exact congrFun ((W.second k).trans (V.second k).symm) t
  · obtain ⟨v, rfl⟩ := L.locate_of_weight ht
    exact congrArg (fun c => (c ⟨p, hp⟩ v).val) hi

theorem first_eq (hi : W.inside = V.inside) {i j : Fin (L.layerSize 1)} (hij : i < j)
    (hc : i ∈ Set.range P.core.toEmbedding ∨ j ∈ Set.range P.core.toEmbedding) (t : Fin n)
    (ht : L.weight t = 2 + ξ) :
    W.chart.bracket (L.locate 1 i) (L.locate 1 j) t = V.chart.bracket (L.locate 1 i) (L.locate 1 j) t :=
  first_eq_of_first (congrArg Prod.fst hi) hij hc t ht

theorem first_core_eq (hi : W.inside = V.inside) (k : Fin s) (p q : Fin n) (hpq : p < q)
    (hp : L.weight p = 1) (hq : L.weight q = 1) (hc : p = P.mark k ∨ q = P.mark k)
    (t : Fin n) (ht : L.weight t = 2 + ξ) : W.chart.bracket p q t = V.chart.bracket p q t := by
  obtain ⟨i, rfl⟩ := L.locate_of_weight hp
  obtain ⟨j, rfl⟩ := L.locate_of_weight hq
  apply first_eq hi ((L.locate 1).lt_iff_lt.mp hpq) _ t ht
  exact hc.elim (fun h => Or.inl ⟨k, (L.locate 1).injective h.symm⟩)
    (fun h => Or.inr ⟨k, (L.locate 1).injective h.symm⟩)

/-- The other first rows use the actual two-outside index. -/
theorem all_first_eq (hi : W.inside = V.inside)
    (ho : ∀ o : P.Outside, ∀ t : Fin (L.layerSize (2 + ξ)),
      W.chart.bracket (L.locate 1 o.val.1.val) (L.locate 1 o.val.2.val) (L.locate (2 + ξ) t) =
        V.chart.bracket (L.locate 1 o.val.1.val) (L.locate 1 o.val.2.val) (L.locate (2 + ξ) t))
    (p q : Fin n) (hpq : p < q) (hp : L.weight p = 1) (hq : L.weight q = 1)
    (t : Fin n) (ht : L.weight t = 2 + ξ) : W.chart.bracket p q t = V.chart.bracket p q t := by
  classical
  obtain ⟨i, rfl⟩ := L.locate_of_weight hp
  obtain ⟨j, rfl⟩ := L.locate_of_weight hq
  have hij := (L.locate 1).lt_iff_lt.mp hpq
  by_cases hc : i ∈ Set.range P.core.toEmbedding ∨ j ∈ Set.range P.core.toEmbedding
  · exact first_eq hi hij hc t ht
  · let o : P.Outside := ⟨(⟨i, fun h => hc (Or.inl h)⟩, ⟨j, fun h => hc (Or.inr h)⟩), hij⟩
    obtain ⟨v, rfl⟩ := L.locate_of_weight ht
    exact ho o v

theorem mixed_eq_of_mixed (hi : W.inside.2.1 = V.inside.2.1) (k : Fin s) (j : Fin (L.layerSize 2)) (hk : k ≤ P.b j)
    (t : Fin n) (ht : L.weight t = 3 + ξ) : W.chart.bracket (L.locate 2 j) (P.mark k) t =
      V.chart.bracket (L.locate 2 j) (P.mark k) t := by
  obtain ⟨i, he⟩ := simsSelectedThirdLabel_exists P.b (j,k) hk
  have hj := congrArg Prod.fst he
  have he' := congrArg Prod.snd he
  change (simsSelectedThirdLabel P.b i).1 = j at hj
  change (simsSelectedThirdLabel P.b i).2 = k at he'
  rw [← hj, ← he']
  by_cases hp : i ∈ Set.range (simsOrderedSelectionLabel P.sel).toEmbedding
  · obtain ⟨z, rfl⟩ := hp
    exact congrFun ((W.third z).trans (V.third z).symm) t
  · obtain ⟨v, rfl⟩ := L.locate_of_weight ht
    exact congrArg (fun c => (c ⟨i, hp⟩ v).val) hi

theorem mixed_eq (hi : W.inside = V.inside) (k : Fin s) (j : Fin (L.layerSize 2)) (hk : k ≤ P.b j)
    (t : Fin n) (ht : L.weight t = 3 + ξ) : W.chart.bracket (L.locate 2 j) (P.mark k) t =
      V.chart.bracket (L.locate 2 j) (P.mark k) t :=
  mixed_eq_of_mixed (congrArg (fun c => c.2.1) hi) k j hk t ht

theorem higher_eq (hi : W.inside = V.inside) (k : Fin s) (p : Fin n) (hp : 3 ≤ L.weight p)
    (t : Fin n) (ht : L.weight t = L.weight p + 1 + ξ) :
    W.chart.bracket p (P.mark k) t = V.chart.bracket p (P.mark k) t := by
  obtain ⟨v, rfl⟩ := L.locate_of_weight ht
  exact congrArg (fun c : SimsCurrentInside P Z.actual ξ => (c.2.2 ⟨p, hp⟩ k v).val) hi

end Erdos1160.Higman.SimsCurrentWitness
