module

public import Erdos1160.HigmanSimsLeadingKernel
public import Erdos1160.HigmanSimsOrdinaryJacobi
public import Erdos1160.HigmanSimsZeroLayerTransport

/-!
# Transport the ordinary leading brackets to common marked layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

attribute [local instance] simsReadLayerCommGroup

/-- Move a bracket along additive equivalences of its three layers. -/
def simsTransportBracket {V W T V' W' T' : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup T] [AddCommGroup V'] [AddCommGroup W'] [AddCommGroup T']
    (eV : V ≃+ V') (eW : W ≃+ W') (eT : T ≃+ T') (B : V →+ W →+ T) : V' →+ W' →+ T' where
  toFun v :=
    { toFun := fun w => eT (B (eV.symm v) (eW.symm w))
      map_zero' := by simp
      map_add' := by simp }
  map_zero' := by ext w; simp
  map_add' := by intro v v'; ext w; simp

@[simp]
theorem simsTransportBracket_apply {V W T V' W' T' : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup T] [AddCommGroup V'] [AddCommGroup W'] [AddCommGroup T']
    (eV : V ≃+ V') (eW : W ≃+ W') (eT : T ≃+ T') (B : V →+ W →+ T) (v : V') (w : W') :
    simsTransportBracket eV eW eT B v w = eT (B (eV.symm v) (eW.symm w)) :=
  rfl

theorem SimsLeadingJacobi.transport {V W T V' W' T' : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup T] [AddCommGroup V'] [AddCommGroup W'] [AddCommGroup T']
    {B : V →+ V →+ W} {μ : W →+ V →+ T} (h : SimsLeadingJacobi B μ)
    (eV : V ≃+ V') (eW : W ≃+ W') (eT : T ≃+ T') :
    SimsLeadingJacobi (simsTransportBracket eV eV eW B) (simsTransportBracket eW eV eT μ) := by
  intro v w z
  simpa only [map_add, map_zero, simsTransportBracket_apply, AddEquiv.symm_apply_apply] using
    congrArg eT (h (eV.symm v) (eV.symm w) (eV.symm z))

/-- Work with both leading operations in one set of marked abelian layers.
The radix and power prefix provides the transport independently of either bracket. -/
theorem SimsStoredChartPrefix.exists_leadingComparison {G H : Type*}
    [Group G] [Group H] [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {n cut : ℕ} {L : SimsWeightChartLayout n 1} {ord : List (Fin n)}
    {X : SimsStoredWeightChart G L ord} {Y : SimsStoredWeightChart H L ord}
    (P : SimsStoredChartPrefix X Y cut 0) (hcut : 4 ≤ cut) :
    ∃ (first : SimsReadAddLayer G 1 ≃+ SimsReadAddLayer H 1)
      (second : SimsReadAddLayer G 2 ≃+ SimsReadAddLayer H 2)
      (third : SimsReadAddLayer G 3 ≃+ SimsReadAddLayer H 3),
      (∀ p hp, first (X.actual.homogeneousMark 1 p hp) = Y.actual.homogeneousMark 1 p hp) ∧
      (∀ p hp, second (X.actual.homogeneousMark 2 p hp) = Y.actual.homogeneousMark 2 p hp) ∧
      (∀ l r, second (X.actual.sliceValue 2 l r) = Y.actual.sliceValue 2 l r) ∧
      (∀ l r, third (X.actual.sliceValue 3 l r) = Y.actual.sliceValue 3 l r) ∧
      SimsLeadingJacobi (simsTransportBracket first first second (simsRightHomogeneousBracket G 1 1))
        (simsTransportBracket second first third (simsRightHomogeneousBracket G 2 1)) := by
  obtain ⟨e₁, h₁, _, _⟩ := P.exists_zeroLayerEquiv Nat.zero_lt_one ((by decide : 2 ≤ 4).trans hcut)
  obtain ⟨e₂, h₂, hslice₂, _⟩ := P.exists_zeroLayerEquiv (by decide : 0 < 2) ((by decide : 3 ≤ 4).trans hcut)
  obtain ⟨e₃, _, hslice₃, _⟩ := P.exists_zeroLayerEquiv (by decide : 0 < 3) hcut
  exact ⟨e₁, e₂, e₃, h₁, h₂, hslice₂, hslice₃,
    SimsLeadingJacobi.transport (simsRightHomogeneousBracket_jacobi_one (G := G)) e₁ e₂ e₃⟩

end Erdos1160.Higman
