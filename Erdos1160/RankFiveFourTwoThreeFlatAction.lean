module

public import Erdos1160.AbelianKernelShearAction
public import Erdos1160.RankFiveFourTwoThreeProjection
import all Erdos1160.RankFiveFourTwoThreeProjection
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The four binary parameters for a trivial projected action
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

local notation "𝔽" => ZMod 2
local notation "N" => InversionFourTwoThreeKernel
local notation "V" => ElementaryFrattiniSixteenKernel

/-- A binary value in the subgroup of doubles of the cyclic factor. -/
def doubleBit : 𝔽 →+ ZMod 4 where
  toFun b := 2 * (b.val : ZMod 4)
  map_zero' := rfl
  map_add' := by decide +kernel

def squareInclusion : Multiplicative 𝔽 →* N :=
  (doubleBit.prod (0 : 𝔽 →+ (Fin 3 → 𝔽))).toMultiplicative

theorem squareInclusion_injective : Function.Injective squareInclusion := by
  intro a b h
  exact Multiplicative.toAdd.injective ((by decide +kernel : Function.Injective doubleBit)
    (congrArg (fun z : N => z.toAdd.1) h))

theorem squareProjection_inclusion (c : Multiplicative 𝔽) : squareProjection (squareInclusion c) = 1 :=
  (by decide +kernel : ∀ c : Multiplicative 𝔽, squareProjection (squareInclusion c) = 1) c

theorem squareProjection_ker : squareProjection.ker = squareInclusion.range := by
  ext z
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := (projection_ker_square z).mp h
    refine ⟨Multiplicative.ofAdd (inversionFourTwoThreeParity a), Multiplicative.toAdd.injective ?_⟩
    apply Prod.ext
    · exact (by decide +kernel : ∀ x : ZMod 4, doubleBit (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x) = 2 • x) _
    · ext i
      change 0 = (2 • a.toAdd.2) i
      rw [two_nsmul]
      exact (CharTwo.add_self_eq_zero _).symm
  · rintro ⟨c,rfl⟩
    exact squareProjection_inclusion c

theorem aut_fix_squareInclusion (α : MulAut N) (c : Multiplicative 𝔽) : α (squareInclusion c) = squareInclusion c := by
  have hmem : α (squareInclusion c) ∈ squareInclusion.range := by
    rw [← squareProjection_ker]
    have hm := (projection_ker_square _).mp (squareProjection_inclusion c)
    obtain ⟨w,hw⟩ := hm
    exact (projection_ker_square _).mpr ⟨α w, by rw [hw,map_pow]⟩
  obtain ⟨d,hd⟩ := hmem
  have hinj := squareInclusion_injective
  have hc : d = 1 ↔ c = 1 := by
    rw [← map_eq_one_iff squareInclusion hinj, ← map_eq_one_iff squareInclusion hinj, hd,
      map_eq_one_iff α α.injective]
  have hdc := (by decide +kernel : ∀ x y : Multiplicative 𝔽, (x = 1 ↔ y = 1) → x = y) _ _ hc
  exact hd.symm.trans (congrArg squareInclusion hdc)

/-- A binary linear map is specified by its values on the coordinate basis. -/
noncomputable def binaryBasisParameters (d : ℕ) (A : Type*) [AddCommGroup A] [Module 𝔽 A] :
    Multiplicative (Fin d → A) ≃* (Multiplicative (Fin d → 𝔽) →* Multiplicative A) where
  toFun b := (((Pi.basisFun 𝔽 (Fin d)).constr 𝔽 b.toAdd).toAddMonoidHom).toMultiplicative
  invFun f := Multiplicative.ofAdd fun i => (f (Multiplicative.ofAdd (Pi.single i 1))).toAdd
  map_mul' x y := by
    apply MonoidHom.ext
    intro v
    have h := map_add ((Pi.basisFun 𝔽 (Fin d)).constr 𝔽) x.toAdd y.toAdd
    exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun h v.toAdd)
  left_inv b := by
    apply Multiplicative.toAdd.injective
    funext i
    change (Pi.basisFun 𝔽 (Fin d)).constr 𝔽 b.toAdd (Pi.single i 1) = b.toAdd i
    exact (by simpa only [Pi.basisFun_apply] using
      (Pi.basisFun 𝔽 (Fin d)).constr_basis 𝔽 b.toAdd i)
  right_inv f := by
    let u := (AddMonoidHom.toMultiplicative.symm f).toZModLinearMap 2
    have h : (Pi.basisFun 𝔽 (Fin d)).constr 𝔽 (fun i => u (Pi.single i 1)) = u := by
      apply (Pi.basisFun 𝔽 (Fin d)).ext
      intro i
      rw [Module.Basis.constr_basis,Pi.basisFun_apply]
    apply MonoidHom.ext
    intro v
    exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun h v.toAdd)

noncomputable abbrev binaryFunctionalParameters (d : ℕ) := binaryBasisParameters d 𝔽

theorem binaryBasisParameters_apply {d : ℕ} {A : Type*} [AddCommGroup A] [Module 𝔽 A]
    (b : Multiplicative (Fin d → A)) (v : Multiplicative (Fin d → 𝔽)) :
    (binaryBasisParameters d A b v).toAdd = ∑ i, v.toAdd i • b.toAdd i := by
  change (Pi.basisFun 𝔽 (Fin d)).constr 𝔽 b.toAdd v.toAdd = _
  simp only [Module.Basis.constr_apply_fintype,Module.Basis.equivFun_apply,Pi.basisFun_repr]

noncomputable def flatAction : V →* MulAut N :=
  (abelianKernelShearAction squareProjection squareInclusion squareProjection_inclusion).comp
    (binaryFunctionalParameters 4).toMonoidHom

theorem flatAction_injective : Function.Injective flatAction :=
  (abelianKernelShearAction_injective _ _ squareProjection_inclusion squareProjection_surjective squareInclusion_injective).comp
    (binaryFunctionalParameters 4).injective

theorem mem_flatAction_range (α : MulAut N) (h : ∀ z, squareProjection (α z) = squareProjection z) :
    α ∈ flatAction.range := by
  obtain ⟨f,hf⟩ := mem_abelianKernelShearAction_range _ _ squareProjection_inclusion
    squareProjection_surjective squareInclusion_injective squareProjection_ker α (aut_fix_squareInclusion α) h
  obtain ⟨v,rfl⟩ := (binaryFunctionalParameters 4).surjective f
  exact ⟨v,hf⟩

end Erdos1160.FourTwoThree
