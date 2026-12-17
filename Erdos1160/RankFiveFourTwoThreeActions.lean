module

public import Erdos1160.RankFiveFourTwoThreeActionSplit

/-!
# Finite coordinates for the two marked actions
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

local notation "𝔽" => ZMod 2
local notation "N" => InversionFourTwoThreeKernel
local notation "B" => Multiplicative (Fin 3 → 𝔽)
local notation "C" => Multiplicative (Fin 2 → 𝔽)
local notation "Param" => Multiplicative (Fin 6 → 𝔽)

def twoRows : Param ≃* Multiplicative (Fin 3 → Fin 2 → 𝔽) where
  toFun s := Multiplicative.ofAdd fun i => ![s.toAdd (Fin.castAdd 3 i), s.toAdd (Fin.natAdd 3 i)]
  invFun t := Multiplicative.ofAdd ![t.toAdd 0 0,t.toAdd 1 0,t.toAdd 2 0,t.toAdd 0 1,t.toAdd 1 1,t.toAdd 2 1]
  left_inv s := by apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> rfl
  right_inv t := by apply Multiplicative.toAdd.injective; funext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by apply Multiplicative.toAdd.injective; funext i j; fin_cases j <;> rfl

noncomputable def lineAction : Param →* MulAut N :=
  (abelianKernelShearAction lineProjection lineInclusion lineProjection_inclusion).comp
    ((twoRows.trans (binaryBasisParameters 3 (Fin 2 → 𝔽))).toMonoidHom)

theorem lineAction_injective : Function.Injective lineAction :=
  (abelianKernelShearAction_injective _ _ lineProjection_inclusion lineProjection_surjective
    lineInclusion_injective).comp (twoRows.trans (binaryBasisParameters 3 (Fin 2 → 𝔽))).injective

theorem lineAction_range : lineAction.range =
    (abelianKernelShearAction lineProjection lineInclusion lineProjection_inclusion).range := by
  change ((abelianKernelShearAction lineProjection lineInclusion lineProjection_inclusion).comp (twoRows.trans (binaryBasisParameters 3 (Fin 2 → 𝔽))).toMonoidHom).range = _
  ext a
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨v,rfl⟩ := (twoRows.trans (binaryBasisParameters 3 (Fin 2 → 𝔽))).surjective f
    exact ⟨v,rfl⟩

def flatMap (s : ElementaryFrattiniSixteenKernel) (z : N) : N :=
  z * squareInclusion (Multiplicative.ofAdd
    (inversionFourTwoThreeParity z * s.toAdd 0 + z.toAdd.2 0 * s.toAdd 1 +
      z.toAdd.2 1 * s.toAdd 2 + z.toAdd.2 2 * s.toAdd 3))

def lineMap (s : Param) (z : N) : N :=
  let h := inversionFourTwoThreeParity z
  let u := z.toAdd.2 1
  let v := z.toAdd.2 2
  z * lineInclusion (Multiplicative.ofAdd
    ![h*s.toAdd 0 + u*s.toAdd 1 + v*s.toAdd 2, h*s.toAdd 3 + u*s.toAdd 4 + v*s.toAdd 5])

theorem flatAction_apply (s : ElementaryFrattiniSixteenKernel) (z : N) : flatAction s z = flatMap s z := by
  change z * squareInclusion ((binaryBasisParameters 4 𝔽 s) (squareProjection z)) = _
  unfold flatMap
  apply congrArg (fun a => z * squareInclusion a)
  apply Multiplicative.toAdd.injective
  rw [binaryBasisParameters_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,smul_eq_mul]
  let h := inversionFourTwoThreeParity z * s.toAdd 0
  let i := z.toAdd.2 0 * s.toAdd 1
  let j := z.toAdd.2 1 * s.toAdd 2
  let k := z.toAdd.2 2 * s.toAdd 3
  change h + (i + (j + k)) = ((h + i) + j) + k
  simp only [add_assoc]

theorem lineAction_apply (s : Param) (z : N) : lineAction s z = lineMap s z := by
  change z * lineInclusion ((binaryBasisParameters 3 (Fin 2 → 𝔽) (twoRows s)) (lineProjection z)) = _
  unfold lineMap
  apply congrArg (fun a => z * lineInclusion a)
  apply Multiplicative.toAdd.injective
  rw [binaryBasisParameters_apply]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  funext i
  fin_cases i
  · exact (add_assoc (inversionFourTwoThreeParity z * s.toAdd 0)
      (z.toAdd.2 1 * s.toAdd 1) (z.toAdd.2 2 * s.toAdd 2)).symm
  · exact (add_assoc (inversionFourTwoThreeParity z * s.toAdd 3)
      (z.toAdd.2 1 * s.toAdd 4) (z.toAdd.2 2 * s.toAdd 5)).symm

end Erdos1160.FourTwoThree
