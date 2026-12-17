module

public import Erdos1160.RankFiveFourTwoThreeFlatAction
import all Erdos1160.RankFiveFourTwoTwoShearMarking
import Mathlib.Data.Fin.VecNotation

/-!
# Marking the line of a nontrivial projected kernel action
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

local notation "𝔽" => ZMod 2
local notation "N" => InversionFourTwoThreeKernel
local notation "V" => ElementaryFrattiniSixteenKernel
local notation "Q" => RankFiveInversionBinaryQuotient
private abbrev W := Fin 3 → 𝔽

private def rotate (w v : W) : W :=
  if w = 0 then v else
    let a := if w 0 = 1 then v 0 else if w 1 = 1 then v 0 + v 1 else v 0 + v 2
    v + a • (w + Pi.single 0 1)

private theorem rotate_twice : ∀ w v : W, rotate w (rotate w v) = v := by decide +kernel
private theorem rotate_add : ∀ w u v : W, rotate w (u + v) = rotate w u + rotate w v := by decide +kernel
private theorem rotate_self : ∀ w : W, w ≠ 0 → rotate w w = Pi.single 0 1 := by decide +kernel

private def rotation (w : W) : W ≃+ W where
  toFun := rotate w
  invFun := rotate w
  left_inv := rotate_twice w
  right_inv := rotate_twice w
  map_add' := rotate_add w

private def kernelRotation (w : W) : MulAut N :=
  (AddEquiv.prodCongr (AddEquiv.refl (ZMod 4)) (rotation w)).toMultiplicative

theorem squareProjection_tail (z : N) (i : Fin 3) : (squareProjection z).toAdd i.succ = z.toAdd.2 i := by
  fin_cases i <;> rfl

/-- After remarking the elementary summand, only its first coordinate can move. -/
theorem exists_singleLineMarking {E : Type} [Group E] [Finite E] (hE : IsPGroup 2 E)
    (S : GroupExtension N E Q) (hΦ : S.inl.range = frattini E) :
    ∃ T : GroupExtension N E Q, T.inl.range = frattini E ∧
      ∀ q z (i : Fin 3), i ≠ 0 → (T.quotientActionOfCommKernel q z).toAdd.2 i = z.toAdd.2 i := by
  obtain ⟨φ,hact,_,hcases⟩ := exists_projectedAction hE S hΦ
  rcases hcases with htriv | ⟨w,hw,hw₀,hh⟩
  · refine ⟨S,hΦ,fun q z i _ => ?_⟩
    have h := congrArg (fun v : V => v.toAdd i.succ) (hact q z).symm
    simpa only [htriv,MonoidHom.one_apply,MulAut.one_apply,squareProjection_tail] using h
  let t : W := fun i => w i.succ
  have ht : t ≠ 0 := by
    intro h
    apply hw
    funext i
    exact Fin.cases hw₀ (fun j => congrFun h j) i
  let u := kernelRotation t
  let T := changeKernel u.symm S
  have hu (q : Q) (z : N) : T.quotientActionOfCommKernel q (u z) = u (S.quotientActionOfCommKernel q z) := by
    obtain ⟨x,rfl⟩ := S.rightHom_surjective q
    have h := projected_changeKernel_conjAct_apply S u x z
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply] at h
    rw [show (changeKernel u.symm S).conjAct x = T.quotientActionOfCommKernel (S.rightHom x) from
      DFunLike.congr_fun T.conjAct_eq_quotientActionOfCommKernel_comp x] at h
    exact h
  refine ⟨T,T.range_inl_eq_ker_rightHom.trans (S.range_inl_eq_ker_rightHom.symm.trans hΦ),fun q z i hi => ?_⟩
  obtain ⟨a,rfl⟩ := u.surjective z
  rw [hu]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ((hh q).1
    (LinearMap.mem_range_self (elementarySixteenDeviation (φ q)) (squareProjection a).toAdd))
  rw [elementarySixteenDeviation_apply, elementarySixteenLinearAction_apply] at hc
  change c • w = (φ q (squareProjection a)).toAdd + (squareProjection a).toAdd at hc
  rw [hact] at hc
  have hmove : (S.quotientActionOfCommKernel q a).toAdd.2 = c • t + a.toAdd.2 := by
    funext j
    have hj := congrFun hc j.succ
    change c * w j.succ = (squareProjection (S.quotientActionOfCommKernel q a)).toAdd j.succ +
      (squareProjection a).toAdd j.succ at hj
    rw [squareProjection_tail,squareProjection_tail] at hj
    change _ = c * w j.succ + a.toAdd.2 j
    rw [hj,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  change rotation t (S.quotientActionOfCommKernel q a).toAdd.2 i = rotation t a.toAdd.2 i
  rw [hmove,map_add]
  have hcs : rotation t (c • t) = c • rotation t t :=
    ZMod.map_smul (rotation t).toAddMonoidHom c t
  have hh' : rotation t t = Pi.single 0 1 := rotate_self _ ht
  rw [hcs,hh']
  change c * (Pi.single 0 (1 : 𝔽) : W) i + _ = _
  rw [Pi.single_eq_of_ne hi,mul_zero,zero_add]

end Erdos1160.FourTwoThree
