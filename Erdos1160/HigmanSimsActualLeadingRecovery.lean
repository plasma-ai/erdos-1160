module

public import Erdos1160.HigmanSimsGradedTransport
public import Erdos1160.HigmanSimsLeadingPropagation
public import Erdos1160.HigmanSimsLeadingRowsCount

import Mathlib.Algebra.Group.Subgroup.Ker

meta import Lean.Elab.Tactic.Omega

/-!
# Recovery of all leading digits in an actual Sims chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] [Group.IsNilpotent R] {n s : ℕ}
variable {L : SimsWeightChartLayout n 1} {P : SimsCurrentSites L s}
variable {Z : SimsStoredWeightChart R L (List.finRange n)}

namespace SimsCurrentWitness

/-- The paid rows and the leading outside first pairs recover every
homogeneous bracket row of an actual stored chart. -/
theorem leadingBracket_eq_of_paid [Finite R] (W V : SimsCurrentWitness P Z 0)
    (hpaid : W.inside = V.inside) (houtside : W.leadingOutside = V.leadingOutside)
    (p q : Fin n) (hpq : p < q) (t : Fin n) (ht : L.weight t = L.weight p + L.weight q) :
    W.chart.bracket p q t = V.chart.bracket p q t := by
  let B := simsRightHomogeneousBracket V.carrier
  obtain ⟨T⟩ := (W.commonPrefix V).exists_gradedTransport cap
  let c (k : Fin s) := V.chart.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge
  have hfirst := congrArg (fun u : SimsCurrentInside P Z.actual 0 => u.1) hpaid
  have hmixed := congrArg (fun u : SimsCurrentInside P Z.actual 0 => u.2.1) hpaid
  obtain ⟨hfirst', hmixed', _⟩ := W.leadingCoreMixed_eq_and_outside_mem_ker V hfirst hmixed
    (T.equiv 1) (T.equiv 2) (T.equiv 3) (T.map_mark 1 Nat.zero_lt_one) (T.map_mark 2 (by decide))
    (T.map_slice 2 (by decide)) (T.map_slice 3 (by decide))
  have hskew := simsRightHomogeneousBracket_skew V.carrier
  have hcoreMark (k : Fin s) (j : ℕ) (hj : 0 < j) (v : SimsReadAddLayer V.carrier j) :
      T.bracket 1 j (c k) v = B 1 j (c k) v := by
    by_cases h₁ : j = 1
    · subst j
      exact hfirst' k v
    have hright : T.bracket j 1 v (c k) = B j 1 v (c k) := by
      by_cases h₂ : j = 2
      · subst j
        exact DFunLike.congr_fun (DFunLike.congr_fun hmixed' v) (c k)
      have h₃ : 3 ≤ j := by omega
      have hmaps : (T.bracket j 1).flip (c k) = (B j 1).flip (c k) := by
        apply AddMonoidHom.eq_of_eqOn_dense (V.chart.actual.homogeneousMarks_generate j hj)
        rintro _ ⟨a, rfl⟩
        have hp : L.weight (L.locate j a) = j := L.locate_weight j a
        have hq : L.weight (P.mark k) = 1 := P.weight_mark k
        have hlt : L.locate j a < P.mark k := P.heavy_lt_mark _ (by omega) k
        change T.bracket j 1 (V.chart.actual.homogeneousMark j _ hp.ge)
            (V.chart.actual.homogeneousMark 1 _ hq.ge) =
          B j 1 (V.chart.actual.homogeneousMark j _ hp.ge)
            (V.chart.actual.homogeneousMark 1 _ hq.ge)
        have hW (t : Fin (L.layerSize (j + 1))) :
            W.chart.bracket (L.locate j a) (P.mark k) (L.locate (j + 1) t) <
              2 ^ W.chart.actual.radixExponent (j + 1) t :=
          (W.bounded _ _ hlt _).trans_eq (W.chart.actual.rawRadix_locate (j + 1) (Nat.succ_pos j) t)
        have hV (t : Fin (L.layerSize (j + 1))) :
            V.chart.bracket (L.locate j a) (P.mark k) (L.locate (j + 1) t) <
              2 ^ V.chart.actual.radixExponent (j + 1) t :=
          (V.bounded _ _ hlt _).trans_eq (V.chart.actual.rawRadix_locate (j + 1) (Nat.succ_pos j) t)
        apply (T.bracket_mark_eq_iff_digits _ _ hlt hp hq hW hV).mpr
        intro t
        exact higher_eq hpaid k (L.locate j a) (hp.symm ▸ h₃) (L.locate (j + 1) t)
          (by simp only [L.locate_weight])
      exact DFunLike.congr_fun hmaps v
    rw [T.bracket_skew 1 j (c k) v, hskew 1 j (c k) v, hright]
  have hcore (x : SimsReadAddLayer V.carrier 1) (hx : x ∈ V.coreClosure) (j : ℕ) (hj : 0 < j)
      (y : SimsReadAddLayer V.carrier j) : B 1 j x y = T.bracket 1 j x y := by
    have he : T.bracket 1 j x = B 1 j x := by
      apply AddMonoidHom.eqOn_closure (f := T.bracket 1 j) (g := B 1 j) ?_ hx
      rintro _ ⟨k, rfl⟩
      exact AddMonoidHom.ext fun v => hcoreMark k j hj v
    exact (DFunLike.congr_fun he y).symm
  by_cases h₁ : L.weight p = 1 ∧ L.weight q = 1
  · exact all_first_eq hpaid (fun o => (W.leadingOutside_eq_iff V o).mp (congrFun houtside o))
      p q hpq h₁.1 h₁.2 t (by simpa only [h₁.1, h₁.2] using ht)
  · let i := L.weight p
    let j := L.weight q
    have hi : 0 < i := (L.min_weight p)
    have hj : 0 < j := (L.min_weight q)
    have hh : 2 ≤ i ∨ 2 ≤ j := by
      dsimp only [i, j] at *
      omega
    have he := simsHomogeneousLeading_eq_of_core hskew T.bracket_skew
      (fun _ _ _ hi hj hk => simsRightHomogeneousBracket_jacobi hi hj hk)
      (fun _ _ _ hi hj hk => T.bracket_jacobi hi hj hk) V.coreClosure hcore
      V.core_generates.1 V.core_generates.2 i j hi hj hh
      (V.chart.actual.homogeneousMark i p le_rfl) (V.chart.actual.homogeneousMark j q le_rfl)
    exact T.leadingRow_eq_of_bracket_mark_eq p q hpq rfl rfl (W.bounded p q hpq) (V.bounded p q hpq)
      he.symm t ht

/-- The recovered homogeneous rows extend the radix and power data to a
common prefix at excess one. -/
theorem leadingPrefix_of_paid [Finite R] (W V : SimsCurrentWitness P Z 0)
    (hpaid : W.inside = V.inside) (houtside : W.leadingOutside = V.leadingOutside) :
    SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup L.weight + 1) 1 := by
  let common := W.commonPrefix V
  refine ⟨common.layer_blocks, common.power, ?_⟩
  intro p q hpq t ht hu
  exact W.leadingBracket_eq_of_paid V hpaid houtside p q hpq t (by omega)

end SimsCurrentWitness

/-- Distinct complete homogeneous slices at a prescribed initial breadth. -/
noncomputable abbrev SimsRealizedLeadingSlices (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (b : ℕ) :=
  Set.range (fun W : {W : SimsCurrentWitness P Z 0 // P.breadth W.chart.actual 2 = b} => W.val.slice)

/-- Every complete leading slice is encoded by the counted first and mixed
rows and the core rows at weights at least three. -/
theorem card_simsRealizedLeadingSlices [Finite R] (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (b : ℕ) :
    Nat.card (SimsRealizedLeadingSlices P Z b) ≤ Nat.card (SimsRealizedLeadingRows P Z b) *
      ∏ p : SimsCurrentSites.Higher L, (2 ^ ∑ t, Z.actual.radixExponent (L.weight p.val + 1) t) ^ s := by
  classical
  let M := SimsRealizedLeadingSlices P Z b
  let H := (p : SimsCurrentSites.Higher L) → Fin s → SimsCurrentDigits Z.actual (L.weight p.val + 1)
  let W (x : M) := Classical.choose x.property
  have hw (x : M) : (W x).val.slice = x.val := Classical.choose_spec x.property
  let encode (x : M) : SimsRealizedLeadingRows P Z b × H :=
    (⟨((W x).val.leadingPaid, (W x).val.leadingOutside), ⟨W x, rfl⟩⟩, (W x).val.inside.2.2)
  have hinj : Function.Injective encode := by
    intro x y he
    have hc := congrArg (fun r : SimsRealizedLeadingRows P Z b × H => r.1.val) he
    have hout := congrArg Prod.snd hc
    have hp := congrArg Prod.fst hc
    have hh := congrArg Prod.snd he
    have hpaid : (W x).val.inside = (W y).val.inside :=
      Prod.ext (congrArg (fun u : SimsLeadingPaid P Z.actual => u.1) hp)
        (Prod.ext (congrArg (fun u : SimsLeadingPaid P Z.actual => u.2) hp) hh)
    apply Subtype.ext
    rw [← hw x, ← hw y]
    funext p q hpq t
    exact Fin.ext ((W x).val.leadingBracket_eq_of_paid (W y).val hpaid hout p q hpq _
      (L.locate_weight _ t))
  refine (Nat.card_le_card_of_injective encode hinj).trans_eq ?_
  rw [Nat.card_prod]
  congr 1
  rw [Nat.card_pi (α := SimsCurrentSites.Higher L)]
  apply Finset.prod_congr rfl
  intro p _
  rw [Nat.card_fun, Nat.card_fin, card_simsCurrentDigits Z.actual (by omega : 0 < L.weight p.val + 1)]

end Erdos1160.Higman
