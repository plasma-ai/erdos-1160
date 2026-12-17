module

public import Erdos1160.ElementaryFrattiniSquareAction
public import Erdos1160.RankFiveThirtyTwoLineChart
import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.RankFiveThirtyTwoLineCoordinates
import Erdos1160.RankSevenFrattiniAction
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/-!
# Coordinates for a rank-five action with a common image line

The scalar coefficient in the image line turns the quotient action into
a linear map to the dual of the kernel.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

local notation "𝔽₂" => ZMod 2

private abbrev KernelSpace := Fin 5 → 𝔽₂
private abbrev QuotientSpace := Fin 5 → 𝔽₂

private theorem rank_five_line_action_linear_data
    (φ : RankFiveThirtyTwoLineQuotient →* MulAut RankFiveThirtyTwoLineKernel)
    (u : KernelSpace) (hu : u ≠ 0)
    (hD : ∀ q : RankFiveThirtyTwoLineQuotient,
      LinearMap.range (rankFiveThirtyTwoDeviation (φ q)) ≤ Submodule.span 𝔽₂ {u} ∧
        rankFiveThirtyTwoDeviation (φ q) u = 0) :
    ∃ (f : KernelSpace →ₗ[𝔽₂] 𝔽₂) (F : QuotientSpace →ₗ[𝔽₂] Module.Dual 𝔽₂ KernelSpace),
      f u = 1 ∧ (∀ q, F q u = 0) ∧
      (∀ q v, rankFiveThirtyTwoDeviation (φ (Multiplicative.ofAdd q)) v = F q v • u) ∧
        Nat.card φ.range = 2 ^ Module.finrank 𝔽₂ F.range := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcoord : ∃ j : Fin 5, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j, hj⟩ := hcoord
  let f : KernelSpace →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj j
  have hf : f u = 1 := (by decide : ∀ z : 𝔽₂, z ≠ 0 → z = 1) (u j) hj
  let D (q : RankFiveThirtyTwoLineQuotient) := rankFiveThirtyTwoDeviation (φ q)
  let T (q : RankFiveThirtyTwoLineQuotient) := rankFiveThirtyTwoLinearAction (φ q)
  have hd (q : RankFiveThirtyTwoLineQuotient) (v : KernelSpace) : D q v = f (D q v) • u := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hD q).1 ⟨v, rfl⟩)
    rw [← hc, map_smul, hf, smul_eq_mul, mul_one]
  have ht (q : RankFiveThirtyTwoLineQuotient) (v : KernelSpace) : T q v = D q v + v := by
    change T q v = T q v - v + v
    rw [sub_add_cancel]
  have hmul (q q' : RankFiveThirtyTwoLineQuotient) (v : KernelSpace) :
      T (q * q') v = T q (T q' v) := by
    change rankFiveThirtyTwoLinearAction (φ (q * q')) v = _
    rw [map_mul]
    rfl
  have hprod (q q' : RankFiveThirtyTwoLineQuotient) (v : KernelSpace) : D q (D q' v) = 0 := by
    rw [hd q' v, map_smul, show D q u = 0 from (hD q).2, smul_zero]
  have hadd (q q' : RankFiveThirtyTwoLineQuotient) (v : KernelSpace) :
      D (q * q') v = D q v + D q' v := by
    change T (q * q') v - v = _
    rw [hmul, ht q' v, map_add, ht q (D q' v), hprod, zero_add, ht q v]
    abel
  have hone (v : KernelSpace) : D 1 v = 0 := by
    change rankFiveThirtyTwoLinearAction (φ 1) v - v = 0
    rw [map_one]
    exact sub_self _
  let F : QuotientSpace →ₗ[𝔽₂] Module.Dual 𝔽₂ KernelSpace :=
    (show QuotientSpace →+ Module.Dual 𝔽₂ KernelSpace from
      { toFun := fun q => f.comp (D (Multiplicative.ofAdd q))
        map_zero' := by
          apply LinearMap.ext
          intro v
          change f (D 1 v) = 0
          rw [hone, map_zero]
        map_add' := by
          intro x y
          apply LinearMap.ext
          intro v
          change f (D (Multiplicative.ofAdd x * Multiplicative.ofAdd y) v) =
            f (D (Multiplicative.ofAdd x) v) + f (D (Multiplicative.ofAdd y) v)
          rw [hadd, map_add] }).toZModLinearMap 2
  let e (a : φ.range) : F.range := ⟨f.comp (rankFiveThirtyTwoDeviation a.val), by
    obtain ⟨q, hq⟩ := a.property
    refine ⟨q.toAdd, ?_⟩
    change f.comp (D q) = _
    rw [show D q = rankFiveThirtyTwoDeviation a.val from congrArg rankFiveThirtyTwoDeviation hq]⟩
  have he_inj : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    obtain ⟨q, hq⟩ := a.property
    obtain ⟨q', hq'⟩ := b.property
    rw [← hq, ← hq']
    apply MulEquiv.ext
    intro z
    apply Multiplicative.toAdd.injective
    have hv := congrArg (fun w : F.range => w.val z.toAdd) h
    change f (rankFiveThirtyTwoDeviation a.val z.toAdd) =
      f (rankFiveThirtyTwoDeviation b.val z.toAdd) at hv
    rw [← hq, ← hq'] at hv
    change f (D q z.toAdd) = f (D q' z.toAdd) at hv
    have hdev : D q z.toAdd = D q' z.toAdd := by rw [hd q z.toAdd, hd q' z.toAdd, hv]
    change T q z.toAdd = T q' z.toAdd
    rw [ht, ht, hdev]
  have he_surj : Function.Surjective e := by
    intro a
    obtain ⟨q, hq⟩ := a.property
    exact ⟨φ.rangeRestrict (Multiplicative.ofAdd q), Subtype.ext hq⟩
  let : Module.Free 𝔽₂ F.range := Module.Free.of_divisionRing 𝔽₂ F.range
  have hcard : Nat.card φ.range = 2 ^ Module.finrank 𝔽₂ F.range := by
    rw [Nat.card_congr ((Equiv.ofBijective e ⟨he_inj, he_surj⟩).trans
      (Module.finBasis 𝔽₂ F.range).equivFun.toEquiv), Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  exact ⟨f, F, hf,
    fun q => (congrArg f (hD (Multiplicative.ofAdd q)).2).trans (map_zero f),
    fun q v => hd (Multiplicative.ofAdd q) v, hcard⟩

private theorem marking_binary_square {d : ℕ} (z : Multiplicative (Fin d → 𝔽₂)) : z ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • z.toAdd) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- A nontrivial common-image-line Frattini action admits one of the three
canonical rank-five markings. -/
theorem exists_rankFiveThirtyTwoLineActionChart_of_common_image_line (P : FiniteGrp.{0})
    (hP : IsPGroup 2 P) (S : GroupExtension RankFiveThirtyTwoLineKernel P RankFiveThirtyTwoLineQuotient)
    (hΦ : S.inl.range = frattini P) (hne : S.quotientActionOfCommKernel ≠ 1)
    (u : (Fin 5 → ZMod 2)) (hu : u ≠ 0)
    (hD : ∀ q : RankFiveThirtyTwoLineQuotient,
      LinearMap.range (rankFiveThirtyTwoDeviation (S.quotientActionOfCommKernel q)) ≤
        Submodule.span (ZMod 2) {u} ∧
      rankFiveThirtyTwoDeviation (S.quotientActionOfCommKernel q) u = 0) :
    ∃ r : Fin 5, (r = 2 ∨ r = 3 ∨ r = 4) ∧ RankFiveThirtyTwoLineActionChart r P := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ := S.quotientActionOfCommKernel
  obtain ⟨f, F, hf, hFu, hDF, hcard⟩ := rank_five_line_action_linear_data φ u hu hD
  let : Module.Free 𝔽₂ F.range := Module.Free.of_divisionRing 𝔽₂ F.range
  let d := Module.finrank 𝔽₂ F.range
  let b : Module.Basis (Fin d) 𝔽₂ F.range := Module.finBasis 𝔽₂ F.range
  have hWu (w : F.range) : w.val u = 0 := by
    obtain ⟨v, hv⟩ := w.property
    rw [← hv]
    exact hFu v
  obtain ⟨hdK, eN, huN, hN⟩ :=
    exists_rankFive_thirtyTwo_line_kernel_coordinates F.range b u hWu f hf
  let r : Fin 5 := ⟨d, by omega⟩
  have hdCard : Nat.card φ.range = 2 ^ d := hcard
  have hdne0 : d ≠ 0 := by
    intro h
    have hc : Nat.card φ.range ≤ 1 := by rw [hdCard, h, pow_zero]
    let : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
    let : Subsingleton φ.range := Finite.card_le_one_iff_subsingleton.mp hc
    apply hne
    apply MonoidHom.ext
    intro q
    change φ q = 1
    exact congrArg (fun w : φ.range => w.val) (Subsingleton.elim (φ.rangeRestrict q) 1)
  have hdne1 : d ≠ 1 := by
    intro h
    apply elementary_frattini_action_card_ne_two hP S hΦ marking_binary_square marking_binary_square
    change Nat.card φ.range = 2
    rw [hdCard, h, pow_one]
  have hd234 : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  have hr234 : r = 2 ∨ r = 3 ∨ r = 4 := by
    rcases hd234 with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  let qCoord : QuotientSpace →ₗ[𝔽₂] (Fin d → 𝔽₂) :=
    b.equivFun.toLinearMap.comp F.rangeRestrict
  have hqSurj : Function.Surjective qCoord := by
    intro z
    obtain ⟨q, hq⟩ := (b.equivFun.symm z).property
    refine ⟨q, ?_⟩
    change b.equivFun (F.rangeRestrict q) = z
    rw [show F.rangeRestrict q = b.equivFun.symm z from Subtype.ext hq, b.equivFun.apply_symm_apply]
  obtain ⟨hdQ, eL, hL⟩ := Higman.exists_binary_coordinate_equiv_of_surjective
    (show Module.finrank 𝔽₂ QuotientSpace = 5 by simp [QuotientSpace]) qCoord hqSurj
  let eK : RankFiveThirtyTwoLineKernel ≃* RankFiveThirtyTwoLineKernel := eN.toAddEquiv.toMultiplicative
  let eQ : RankFiveThirtyTwoLineQuotient ≃* RankFiveThirtyTwoLineQuotient := eL.toAddEquiv.toMultiplicative
  choose x hx using fun i : Fin 5 =>
    S.rightHom_surjective (eQ.symm (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient (changeKernel eK.symm S) eQ
  have hT (i : Fin 5) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change eQ (S.rightHom (x i)) = _
    rw [hx i, eQ.apply_symm_apply]
  have hread (i : Fin 5) (j : Fin d) :
      b.equivFun (F.rangeRestrict (eL.symm (Pi.single i 1))) j =
        (Pi.single i (1 : 𝔽₂) : QuotientSpace) (Fin.castLE hdQ j) := by
    change qCoord (eL.symm (Pi.single i 1)) j = _
    rw [hL, eL.apply_symm_apply]
  have hactive (i : Fin 5) (hi : i.val < r.val) (v : KernelSpace) :
      F (eL.symm (Pi.single i 1)) v = eN v (rankFiveThirtyTwoLineCoordinate r i hi) := by
    let j : Fin d := ⟨i.val, hi⟩
    have hrow : F.rangeRestrict (eL.symm (Pi.single i 1)) = b j := by
      apply b.equivFun.injective
      funext k
      rw [hread, Module.Basis.equivFun_self]
      by_cases h : j = k
      · subst k
        have hji : Fin.castLE hdQ j = i := Fin.ext rfl
        rw [hji, Pi.single_eq_same, ite_eq_left rfl]
      · have hne' : Fin.castLE hdQ k ≠ i := by
          intro hki
          apply h
          exact Fin.ext ((congrArg Fin.val hki).symm)
        rw [Pi.single_eq_of_ne hne', ite_eq_right h]
    change (F.rangeRestrict (eL.symm (Pi.single i 1))).val v = _
    rw [hrow]
    exact hN v j
  have hpassive (i : Fin 5) (hi : ¬ i.val < r.val) :
      F (eL.symm (Pi.single i 1)) = 0 := by
    have hrow : F.rangeRestrict (eL.symm (Pi.single i 1)) = 0 := by
      apply b.equivFun.injective
      funext j
      rw [hread, map_zero]
      apply Pi.single_eq_of_ne
      intro hji
      apply hi
      have hval := congrArg Fin.val hji
      change j.val = i.val at hval
      exact hval ▸ j.isLt
    exact congrArg (fun a : F.range => a.val) hrow
  have hconj (i : Fin 5) (z : RankFiveThirtyTwoLineKernel) :
      T.conjAct (x i) z = eK (S.conjAct (x i) (eK.symm z)) := by
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change x i * S.inl (eK.symm z) * (x i)⁻¹ =
      S.inl (eK.symm (eK (S.conjAct (x i) (eK.symm z))))
    rw [eK.symm_apply_apply, S.inl_conjAct_comm]
  have hformula (i : Fin 5) (z : RankFiveThirtyTwoLineKernel) :
      (T.conjAct (x i) z).toAdd =
        F (eL.symm (Pi.single i 1)) (eN.symm z.toAdd) • (Pi.single 0 1 : KernelSpace) +
          z.toAdd := by
    have hφ : S.conjAct (x i) = φ (Multiplicative.ofAdd (eL.symm (Pi.single i 1))) := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx i]
      rfl
    rw [hconj, hφ]
    let q : RankFiveThirtyTwoLineQuotient := Multiplicative.ofAdd (eL.symm (Pi.single i 1))
    let v := eN.symm z.toAdd
    change eN (rankFiveThirtyTwoLinearAction (φ q) v) = F q.toAdd v • _ + _
    have hlin : rankFiveThirtyTwoLinearAction (φ q) v =
        rankFiveThirtyTwoDeviation (φ q) v + v := by
      change _ = rankFiveThirtyTwoLinearAction (φ q) v - v + v
      rw [sub_add_cancel]
    have hdev : rankFiveThirtyTwoDeviation (φ q) v = F q.toAdd v • u :=
      hDF q.toAdd v
    rw [hlin, hdev, map_add, map_smul, huN]
    exact congrArg (fun y => F q.toAdd v • (Pi.single 0 1 : KernelSpace) + y)
      (eN.apply_symm_apply z.toAdd)
  refine ⟨r, hr234, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  apply MulEquiv.ext
  intro z
  apply Multiplicative.toAdd.injective
  rw [hformula]
  by_cases hi : i.val < r.val
  · rw [rankFiveThirtyTwoLineAction_toAdd r i hi, hactive i hi, eN.apply_symm_apply, ← Pi.single_smul,
      smul_eq_mul, mul_one, add_comm]
  · rw [rankFiveThirtyTwoLineAction_passive r i hi, MulAut.one_apply, hpassive i hi]
    simp

end Erdos1160

/-- info: 'Erdos1160.exists_rankFiveThirtyTwoLineActionChart_of_common_image_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rankFiveThirtyTwoLineActionChart_of_common_image_line
