module

public import Erdos1160.RankFiveMixedSixteenProjectedRows
public import Erdos1160.ElementaryBinaryWordChart
public import Erdos1160.OrderThreeExtensionCount
import Erdos1160.BinaryActionFour
import Erdos1160.RankSevenFrattiniAction

/-!
# Marked lifts for the projected mixed abelian action

An injective parametrization of an action image by the binary matrices
turns the eighty marked rows into choices of quotient coordinates and lifts.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private abbrev MarkedQuotient := Multiplicative (Fin 5 → ZMod 2)

private abbrev markedBasis (i : Fin 5) : MarkedQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

/-- A surjective bottom projection can be marked by one of the eighty rows.
The indexing of the five lifts agrees with the selected row. -/
theorem exists_mixedProjectedActionMarkedLifts {N P : Type*} [CommGroup N] [Group P]
    (S : GroupExtension N P (Multiplicative (Fin 5 → ZMod 2)))
    (A : Fin 16 → MulAut N) (hAinj : Function.Injective A) (hA0 : A 0 = 1)
    (hAxor : ∀ a b, A (a ^^^ b) = A a * A b)
    (hparam : ∀ x : P, ∃ i : Fin 16, A i = S.conjAct x)
    (X : Finset (Fin 16)) (hX : ∀ t, t ∈ X ↔ A t ∈ S.quotientActionOfCommKernel.range)
    (hproj : X.image mixedProjectedActionBottom = Finset.univ) :
    ∃ (j : Fin 80) (S' : GroupExtension N P (Multiplicative (Fin 5 → ZMod 2))) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S' x) ∧
        ∀ i, S'.conjAct (x i) = A (mixedProjectedActionRow j i) := by
  let φ := S.quotientActionOfCommKernel
  have h0 : 0 ∈ X := (hX 0).mpr (hA0.symm ▸ φ.range.one_mem)
  have hclosed (a : Fin 16) (ha : a ∈ X) (b : Fin 16) (hb : b ∈ X) : a ^^^ b ∈ X := by
    apply (hX _).mpr
    rw [hAxor]
    exact φ.range.mul_mem ((hX a).mp ha) ((hX b).mp hb)
  obtain ⟨j, hj⟩ := exists_mixedProjectedActionRow X h0 hclosed hproj
  let f : MixedProjectedActionRowDomain j →* MulAut N :=
    { toFun := fun v => A (mixedProjectedActionRowValue j v)
      map_one' := by rw [mixedProjectedActionRowValue_one, hA0]
      map_mul' := fun v w => by rw [mixedProjectedActionRowValue_mul, hAxor] }
  have hf : Function.Injective f := hAinj.comp (mixedProjectedActionRowValue_injective j)
  have heq : φ.range = f.range := by
    ext a
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨y, hy⟩ := S.rightHom_surjective q
      obtain ⟨i, hi⟩ := hparam y
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy] at hi
      have hq : φ q ∈ φ.range := ⟨q, rfl⟩
      have hin := (hX i).mpr (hi.symm ▸ hq)
      obtain ⟨v, hv⟩ := (hj i).mp hin
      exact ⟨v, (congrArg A hv).trans hi⟩
    · rintro ⟨v, rfl⟩
      exact (hX _).mp ((hj _).mpr ⟨v, rfl⟩)
  let e := MonoidHom.ofInjective hf
  let k : φ.range ≃* MixedProjectedActionRowDomain j := (MulEquiv.subgroupCongr heq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ k
  have hmark (i : Fin 5) : φ (w (markedBasis i)) = A (mixedProjectedActionRow j i) := by
    let q := φ.rangeRestrict (w (markedBasis i))
    have hq : k q = Multiplicative.ofAdd
        (fun l : Fin (mixedProjectedActionRowRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
          (Fin.castLE hDim l)) :=
      Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
    have hback : f (k q) = q.val := by
      change f (e.symm (MulEquiv.subgroupCongr heq q)) = _
      exact congrArg Subtype.val (e.apply_symm_apply _)
    calc
      _ = f (k q) := hback.symm
      _ = A (mixedProjectedActionRow j i) := by
        rw [hq]
        exact congrArg A (mixedProjectedActionRowValue_basis j hDim i)
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (w (markedBasis i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 5) : T.rightHom (x i) = markedBasis i := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨j, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
    MonoidHom.comp_apply, hx i]
  exact hmark i

end Erdos1160

/-- info: 'Erdos1160.exists_mixedProjectedActionMarkedLifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_mixedProjectedActionMarkedLifts
