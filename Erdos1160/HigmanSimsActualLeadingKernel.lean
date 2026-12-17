module

public import Erdos1160.HigmanSimsTransportedLeadingBrackets
public import Erdos1160.HigmanSimsOrdinaryRowRead
public import Erdos1160.HigmanSimsRealizedCurrentCount

import Erdos1160.HigmanSimsRightOrdinaryBracketSkew

/-!
# The leading kernel constraint for actual stored charts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

attribute [local instance] simsReadLayerCommGroup

variable {R : Type*} [Group R] [Group.IsNilpotent R] {n s : ℕ}
variable {L : SimsWeightChartLayout n 1} {P : SimsCurrentSites L s}
variable {Z : SimsStoredWeightChart R L (List.finRange n)}

private theorem sliceValue_eq_of_layer_digits_eq {G : Type*} [Group G]
    (X : SimsActualWeightChart G L) (u : ℕ) (r t : Fin n → ℕ)
    (h : ∀ j : Fin (L.layerSize u), r (L.locate u j) = t (L.locate u j)) :
    X.sliceValue u (List.finRange n) r = X.sliceValue u (List.finRange n) t := by
  rw [X.sliceValue_finRange, X.sliceValue_finRange]
  apply Finset.sum_congr rfl
  intro j _
  rw [h]

private theorem one_bracket_skew {G : Type*} [Group G] (x y : SimsReadAddLayer G 1) :
    simsRightHomogeneousBracket G 1 1 x y = -simsRightHomogeneousBracket G 1 1 y x := by
  exact simsRightHomogeneousBracket_skew G 1 1 x y

namespace SimsCurrentWitness

/-- The paid leading rows identify both the core first rows and the mixed
bracket under a specified marked comparison. They also constrain every
outside difference in each reference core adjoint kernel. -/
theorem leadingCoreMixed_eq_and_outside_mem_ker (W V : SimsCurrentWitness P Z 0)
    (hfirst : W.inside.1 = V.inside.1) (hmixed : W.inside.2.1 = V.inside.2.1)
    (e₁ : SimsReadAddLayer W.carrier 1 ≃+ SimsReadAddLayer V.carrier 1)
    (e₂ : SimsReadAddLayer W.carrier 2 ≃+ SimsReadAddLayer V.carrier 2)
    (e₃ : SimsReadAddLayer W.carrier 3 ≃+ SimsReadAddLayer V.carrier 3)
    (he₁ : ∀ p hp, e₁ (W.chart.actual.homogeneousMark 1 p hp) = V.chart.actual.homogeneousMark 1 p hp)
    (he₂ : ∀ p hp, e₂ (W.chart.actual.homogeneousMark 2 p hp) = V.chart.actual.homogeneousMark 2 p hp)
    (hslice₂ : ∀ l r, e₂ (W.chart.actual.sliceValue 2 l r) = V.chart.actual.sliceValue 2 l r)
    (hslice₃ : ∀ l r, e₃ (W.chart.actual.sliceValue 3 l r) = V.chart.actual.sliceValue 3 l r) :
    let B := simsTransportBracket e₁ e₁ e₂ (simsRightHomogeneousBracket W.carrier 1 1)
    let μ := simsTransportBracket e₂ e₁ e₃ (simsRightHomogeneousBracket W.carrier 2 1)
    (∀ (k : Fin s) (v : SimsReadAddLayer V.carrier 1),
      B (V.chart.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge) v =
        simsRightHomogeneousBracket V.carrier 1 1
          (V.chart.actual.homogeneousMark 1 (P.mark k) (P.weight_mark k).ge) v) ∧
    μ = simsRightHomogeneousBracket V.carrier 2 1 ∧
    ∀ h : SimsReadAddLayer V.carrier 1, h ∈ V.coreClosure →
      ∀ {i j : Fin (L.layerSize 1)}, i < j →
        V.chart.actual.sliceValue 2 (List.finRange n) (W.chart.bracket (L.locate 1 i) (L.locate 1 j)) -
          V.chart.actual.sliceValue 2 (List.finRange n) (V.chart.bracket (L.locate 1 i) (L.locate 1 j)) ∈
            ((simsRightHomogeneousBracket V.carrier 2 1).flip h).ker := by
  have hJ := SimsLeadingJacobi.transport (simsRightHomogeneousBracket_jacobi_one (G := W.carrier)) e₁ e₂ e₃
  let B := simsTransportBracket e₁ e₁ e₂ (simsRightHomogeneousBracket W.carrier 1 1)
  let B' := simsRightHomogeneousBracket V.carrier 1 1
  let μ := simsTransportBracket e₂ e₁ e₃ (simsRightHomogeneousBracket W.carrier 2 1)
  let μ' := simsRightHomogeneousBracket V.carrier 2 1
  let x (a : Fin (L.layerSize 1)) := V.chart.actual.homogeneousMark 1 (L.locate 1 a) (L.locate_weight 1 a).ge
  let y (a : Fin (L.layerSize 2)) := V.chart.actual.homogeneousMark 2 (L.locate 2 a) (L.locate_weight 2 a).ge
  let c (k : Fin s) := x (P.core k)
  have hBs (a b : Fin (L.layerSize 1)) (hab : a < b) :
      B (x a) (x b) = V.chart.actual.sliceValue 2 (List.finRange n) (W.chart.bracket (L.locate 1 a) (L.locate 1 b)) := by
    dsimp only [B, x]
    rw [simsTransportBracket_apply, ← he₁ _ (L.locate_weight 1 a).ge, ← he₁ _ (L.locate_weight 1 b).ge,
      AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      W.chart.homogeneousBracket_eq_sliceValue _ _ ((L.locate 1).strictMono hab)
        (L.locate_weight 1 a) (L.locate_weight 1 b), hslice₂]
  have hB's (a b : Fin (L.layerSize 1)) (hab : a < b) :
      B' (x a) (x b) = V.chart.actual.sliceValue 2 (List.finRange n) (V.chart.bracket (L.locate 1 a) (L.locate 1 b)) :=
    V.chart.homogeneousBracket_eq_sliceValue _ _ ((L.locate 1).strictMono hab) (L.locate_weight 1 a) (L.locate_weight 1 b)
  have hfirst' (a b : Fin (L.layerSize 1)) (hab : a < b)
      (hc : a ∈ Set.range P.core.toEmbedding ∨ b ∈ Set.range P.core.toEmbedding) :
      B (x a) (x b) = B' (x a) (x b) := by
    rw [hBs a b hab, hB's a b hab]
    apply sliceValue_eq_of_layer_digits_eq
    intro t
    exact first_eq_of_first hfirst hab hc _ (L.locate_weight 2 t)
  have hdiag (v : SimsReadAddLayer V.carrier 1) : B v v = B' v v := by
    simp [B, B', simsRightHomogeneousBracket_one_self]
  have hskew (v w : SimsReadAddLayer V.carrier 1) : B v w = -B w v := by
    simp only [B, simsTransportBracket_apply]
    rw [one_bracket_skew (e₁.symm v) (e₁.symm w), map_neg]
  have hcore_mark (k : Fin s) (a : Fin (L.layerSize 1)) : B (c k) (x a) = B' (c k) (x a) := by
    rcases lt_trichotomy (P.core k) a with hl | he | hg
    · exact hfirst' _ _ hl (Or.inl ⟨k, rfl⟩)
    · rw [← he]
      exact hdiag _
    · dsimp only [c]
      rw [hskew, one_bracket_skew (x (P.core k)) (x a)]
      exact congrArg Neg.neg (hfirst' _ _ hg (Or.inr ⟨k, rfl⟩))
  have hleft (k : Fin s) (v : SimsReadAddLayer V.carrier 1) : B (c k) v = B' (c k) v := by
    apply DFunLike.congr_fun _ v
    apply AddMonoidHom.eq_of_eqOn_dense (V.chart.actual.homogeneousMarks_generate 1 Nat.zero_lt_one)
    rintro _ ⟨a, rfl⟩
    exact hcore_mark k a
  have hright (k : Fin s) (v : SimsReadAddLayer V.carrier 1) : B v (c k) = B' v (c k) := by
    rw [hskew, show B' v (c k) = -B' (c k) v from one_bracket_skew v (c k), hleft]
  have hpivot (a : Fin (L.layerSize 2)) : B (c (P.a a)) (c (P.b a)) = y a := by
    rw [hleft, hB's _ _ (P.core.strictMono (P.lt a))]
    change V.chart.actual.sliceValue 2 (List.finRange n) (V.chart.bracket (P.mark (P.a a)) (P.mark (P.b a))) = y a
    rw [V.second]
    simp only [SimsActualWeightChart.sliceValue_finRange, (L.locate 2).injective.eq_iff,
      ite_smul, one_nsmul, zero_nsmul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, y]
  have hgen : AddSubgroup.closure (Set.range fun a => B (c (P.a a)) (c (P.b a))) = ⊤ := by
    simp only [hpivot]
    exact V.chart.actual.homogeneousMarks_generate 2 (by decide)
  have hselect (k : Fin s) (a : Fin (L.layerSize 2)) (hk : k ≤ P.b a) : μ (y a) (c k) = μ' (y a) (c k) := by
    have h₂ : L.weight (L.locate 2 a) = 2 := L.locate_weight 2 a
    have h₁ : L.weight (P.mark k) = 1 := P.weight_mark k
    have hord := P.heavy_lt_mark (L.locate 2 a) (by rw [h₂]; decide) k
    change μ (V.chart.actual.homogeneousMark 2 _ h₂.ge) (V.chart.actual.homogeneousMark 1 _ h₁.ge) = _
    rw [simsTransportBracket_apply, ← he₂ _ h₂.ge, ← he₁ _ h₁.ge, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      W.chart.homogeneousBracket_eq_sliceValue _ _ hord h₂ h₁, hslice₃]
    change _ = simsRightHomogeneousBracket V.carrier 2 1
      (V.chart.actual.homogeneousMark 2 _ h₂.ge) (V.chart.actual.homogeneousMark 1 _ h₁.ge)
    rw [V.chart.homogeneousBracket_eq_sliceValue _ _ hord h₂ h₁]
    apply sliceValue_eq_of_layer_digits_eq
    intro t
    exact mixed_eq_of_mixed hmixed k a hk _ (L.locate_weight 3 t)
  obtain ⟨hμ, hkernel⟩ := simsLeadingMixed_eq_and_outside_mem_ker B B' μ μ' c P.a P.b P.lt
    hgen hleft hright (fun k a hk => by rw [hpivot]; exact hselect k a hk) hJ simsRightHomogeneousBracket_jacobi_one
  refine ⟨hleft, hμ, ?_⟩
  intro h hh i j hij
  have hk := hkernel h hh (x i) (x j)
  rw [hμ, hBs i j hij, hB's i j hij] at hk
  exact hk

/-- At excess zero, the paid first and mixed rows put every remaining
leading first-layer row difference in each reference core adjoint kernel. -/
theorem leadingOutside_mem_ker (W V : SimsCurrentWitness P Z 0)
    (hfirst : W.inside.1 = V.inside.1) (hmixed : W.inside.2.1 = V.inside.2.1)
    (h : SimsReadAddLayer V.carrier 1) (hh : h ∈ V.coreClosure)
    {i j : Fin (L.layerSize 1)} (hij : i < j) :
    V.chart.actual.sliceValue 2 (List.finRange n) (W.chart.bracket (L.locate 1 i) (L.locate 1 j)) -
      V.chart.actual.sliceValue 2 (List.finRange n) (V.chart.bracket (L.locate 1 i) (L.locate 1 j)) ∈
      ((simsRightHomogeneousBracket V.carrier 2 1).flip h).ker := by
  have common := (W.commonPrefix V).allCuts_of_weight_lt cap 4
  obtain ⟨e₁, e₂, e₃, he₁, he₂, hslice₂, hslice₃, _⟩ := common.exists_leadingComparison le_rfl
  exact (W.leadingCoreMixed_eq_and_outside_mem_ker V hfirst hmixed e₁ e₂ e₃ he₁ he₂ hslice₂ hslice₃).2.2 h hh hij

end SimsCurrentWitness

end Erdos1160.Higman
