module

public import Erdos1160.BinaryEchelonMarkedActions
import all Erdos1160.BinaryEchelonMarkedActions
import Erdos1160.BinaryExtensionRelatorChart
import Erdos1160.BinaryActionNormalize
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Changing one quotient generator in a reduced action chart
-/

@[expose] public section

namespace Erdos1160

local notation "𝔽" => ZMod 2
local notation "Q₅" => Multiplicative (Fin 5 → 𝔽)

/-- Add the source row to a distinct target row. Equal indices retain the input. -/
def binaryRowShear {N : Type*} [Mul N] (w : Fin 5 → N) (a b i : Fin 5) : N :=
  if i = a ∧ a ≠ b then w i * w b else w i

theorem exists_binaryEchelonShearedActionCharts {n : ℕ} {N : Type} [CommGroup N]
    (B : Multiplicative (Fin n → 𝔽) →* MulAut N)
    {P : FiniteGrp.{0}} (S : GroupExtension N P (Q₅))
    (q : Q₅ →* Multiplicative (Fin n → 𝔽)) (hq : ∀ x, B (q x) = S.quotientActionOfCommKernel x) :
    ∃ c : BinaryEchelonCode n, c.1.card ≤ 5 ∧
      (∃ u : Q₅ ≃* Q₅, ∀ i, q (u (Multiplicative.ofAdd (Pi.single i 1))) = binaryEchelonMark c i) ∧
      ∀ a b, RankFiveAbelianActionChart (fun i => B (binaryRowShear (binaryEchelonMark c) a b i)) P := by
  let φ := S.quotientActionOfCommKernel
  let f := (AddMonoidHom.toMultiplicative.symm q).toZModLinearMap 2
  obtain ⟨c,L,hr,hL⟩ := mark_linear f
  let u := L.symm.toAddEquiv.toMultiplicative
  have hur (i : Fin 5) : φ (u (Multiplicative.ofAdd (Pi.single i 1))) = B (binaryEchelonMark c i) := by
    rw [← hq]
    exact congrArg B (congrArg Multiplicative.ofAdd (hL i))
  refine ⟨c,hr,⟨u,fun i => congrArg Multiplicative.ofAdd (hL i)⟩,fun a b => ?_⟩
  let idmark (i : Fin 5) : Q₅ := Multiplicative.ofAdd (Pi.single i 1)
  have hex : ∃ e : Q₅ ≃* Q₅, ∀ i, e (idmark i) = binaryRowShear idmark a b i := by
    by_cases hab : a = b
    · exact ⟨MulEquiv.refl _,fun i => by simp [binaryRowShear,hab]⟩
    let g : (Fin 5 → 𝔽) →ₗ[𝔽] 𝔽 := LinearMap.proj a
    have hg : g (Pi.single b 1) = 0 := Pi.single_eq_of_ne hab _
    let e := LinearEquiv.transvection hg
    refine ⟨e.toAddEquiv.toMultiplicative,fun i => ?_⟩
    apply Multiplicative.toAdd.injective
    change e (Pi.single i 1) = _
    rw [LinearEquiv.transvection.apply]
    by_cases hi : i = a
    · subst i
      simp [binaryRowShear,idmark,hab,g,toAdd_mul]
    · simp [binaryRowShear,idmark,hi,g]
  obtain ⟨e,he⟩ := hex
  let w := e.trans u
  let T := remarkExtensionQuotient S w.symm
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (w (idmark i))
  refine ⟨T,x,elementaryExtensionWord_bijective_of_binary_lifts T x (fun i => ?_),fun i => ?_⟩
  · change w.symm (S.rightHom (x i)) = _
    rw [hx,w.symm_apply_apply]
  · rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
    change φ (u (e (idmark i))) = _
    rw [he]
    unfold binaryRowShear
    change φ (u (if i = a ∧ a ≠ b then idmark i * idmark b else idmark i)) =
      B (if i = a ∧ a ≠ b then binaryEchelonMark c i * binaryEchelonMark c b else binaryEchelonMark c i)
    by_cases h : i = a ∧ a ≠ b
    · rw [ite_eq_left h, ite_eq_left h, map_mul, map_mul, hur, hur, map_mul]
    · rw [ite_eq_right h, ite_eq_right h]
      exact hur i

end Erdos1160
