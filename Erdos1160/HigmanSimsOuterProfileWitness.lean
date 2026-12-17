module

public import Erdos1160.HigmanSimsOuterProfile

/-!
# Attaching a prescribed Sims chart to its finite outer profile
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ}

namespace SimsOuterProfile

variable (P : SimsOuterProfile m d c)

abbrev size := P.1.length
abbrev layout := P.2.1.val.val
abbrev coreSize := P.2.2.1.val
abbrev sites := P.2.2.2.1
abbrev radixExponent := SimsRadixComposition.decode (n := P.size) (m := m) ⟨P.1, rfl⟩ P.layout
abbrev height := simsRadixProfileHeight P.1 P.2.1
abbrev breadth := P.2.2.2.2.decode

/-- This stored chart realizes the profile on the original group. -/
structure Witness (P : SimsOuterProfile m d c) (G : Type*) [Group G] [Finite G] where
  chart : SimsStoredWeightChart G P.layout (List.finRange P.size)
  radix : chart.actual.radixExponent = P.radixExponent
  breadth : ∀ i, 0 < i → P.sites.breadth chart.actual i = P.breadth i
  boundedPower : ∀ p t, chart.power p t < chart.actual.rawRadix t
  boundedBracket : ∀ p q t, chart.bracket p q t < chart.actual.rawRadix t
  second : ∀ j, chart.bracket (P.sites.mark (P.sites.a j)) (P.sites.mark (P.sites.b j)) =
    fun t => if t = P.layout.locate 2 j then 1 else 0
  third : ∀ j, chart.bracket (P.layout.locate 2 (P.sites.thirdSite j).1) (P.sites.mark (P.sites.thirdSite j).2) =
    fun t => if t = P.layout.locate 3 j then 1 else 0
  even : ∀ i (p q : Fin (P.layout.layerSize (i + 1))),
    Even (chart.power (P.layout.locate (i + 1) p) (P.layout.locate (i + 1) q))

end SimsOuterProfile

variable {G : Type*} [Group G] [Finite G]

private theorem exists_outerProfile_of_composition {n s : ℕ} {L : SimsWeightChartLayout n 1}
    (P : SimsCurrentSites L s) (X : SimsStoredWeightChart G L (List.finRange n))
    (z : SimsRadixComposition n m) (hz : z.decode L = X.actual.radixExponent)
    (hw : ∀ t, L.weight t ≤ c) (hd : L.layerSize 1 = d)
    (hp : ∀ p t, X.power p t < X.actual.rawRadix t)
    (hb : ∀ p q t, X.bracket p q t < X.actual.rawRadix t)
    (hsecond : ∀ j, X.bracket (P.mark (P.a j)) (P.mark (P.b j)) =
      fun t => if t = L.locate 2 j then 1 else 0)
    (hthird : ∀ j, X.bracket (L.locate 2 (P.thirdSite j).1) (P.mark (P.thirdSite j).2) =
      fun t => if t = L.locate 3 j then 1 else 0)
    (heven : ∀ i (p q : Fin (L.layerSize (i + 1))), Even (X.power (L.locate (i + 1) p) (L.locate (i + 1) q))) :
    ∃ (F : SimsOuterProfile m d c) (W : F.Witness G), F.size = n ∧ HEq F.layout L ∧
      F.coreSize = s ∧ HEq F.sites P ∧ HEq W.chart X := by
  obtain ⟨z, hlen⟩ := z
  subst n
  let R : SimsRankLayout z.length d c := ⟨⟨L, hw⟩, hd⟩
  have hs : s ≤ d := by
    simpa only [Fintype.card_fin, hd] using Fintype.card_le_of_injective P.core P.core.injective
  let B := P.breadthCode X.actual c
  have hheight (i : ℕ) : simsRadixProfileHeight z R i = ∑ j, X.actual.radixExponent i j :=
    congrArg (fun r : (i : ℕ) → Fin (L.layerSize i) → ℕ => ∑ j, r i j) hz
  let B' : SimsBreadthAlphabet (simsRadixProfileHeight z R) c := fun i =>
    ⟨(B i).val, by rw [hheight, hheight]; exact (B i).isLt⟩
  have hdecode (i : ℕ) : B'.decode i = B.decode i := by
    by_cases h : i ∈ Finset.Icc 1 c <;> simp [SimsBreadthAlphabet.decode, B', h]
  let F : SimsOuterProfile m d c := ⟨z, R, ⟨s, Nat.lt_succ_of_le hs⟩, P, B'⟩
  have hbr (i : ℕ) (hi : 0 < i) : P.breadth X.actual i = F.breadth i :=
    ((hdecode i).trans (P.decode_breadthCode X.actual hw hi)).symm
  exact ⟨F, ⟨X, hz.symm, hbr, hp, hb, hsecond, hthird, heven⟩, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl⟩

/-- Attach the actual chart to the finite outer metadata. The stored
presentation and its defining sites remain identified across the length cast. -/
theorem SimsPrescribedChart.exists_outerProfile {S : SimsPrescribedFirstSecond G}
    (C : SimsPrescribedChart S) (hcard : Nat.card G = 2 ^ m) (hd : Group.rank G = d)
    (hw : ∀ t, C.layout.weight t ≤ c) :
    ∃ (P : SimsOuterProfile m d c) (W : P.Witness G), P.size = C.size ∧ HEq P.layout C.layout ∧
      P.coreSize = S.flag.length ∧ HEq P.sites C.sites ∧ HEq W.chart C.chart := by
  obtain ⟨z, hz⟩ := C.exists_radixComposition hcard
  exact exists_outerProfile_of_composition C.sites C.chart z hz hw (C.first_rank.trans hd)
    C.bounded_power C.bounded_bracket C.second C.third (C.sameLayerPower_even (IsPGroup.of_card hcard))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsPrescribedChart.exists_outerProfile' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsPrescribedChart.exists_outerProfile
