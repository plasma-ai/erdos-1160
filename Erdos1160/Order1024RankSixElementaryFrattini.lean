module

public import Erdos1160.ElementaryFrattiniSixteenCommonLine
import Erdos1160.RankFiveLineKernelCoordinates
import Erdos1160.RankSevenFrattiniAction
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.RankFiveLineActionChart
import all Erdos1160.CommonFixedFrattiniChart
import all Erdos1160.CoupledActiveExtension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/-!
# Noncentral elementary Frattini subgroups at rank six

The common image line of the conjugation action has two or three active
lifts. Normalizing the passive lifts counts both cases at order 1024.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

private abbrev RankSixLineQuotient := Multiplicative (Fin 6 → ZMod 2)

local instance rankSixLineKernelFintype : Fintype ElementaryFrattiniSixteenKernel :=
  inferInstanceAs (Fintype (Fin 4 → ZMod 2))

/-- The kernel coordinate read by an active lift. -/
private def rankSixLineCoordinate (r : Fin 4) (i : Fin 6) (hi : i.val < r.val) : Fin 4 :=
  ⟨i.val + 1, by omega⟩

/-- The first `r` lifts act by the canonical transvections. -/
private def rankSixLineAction (r : Fin 4) (i : Fin 6) : MulAut ElementaryFrattiniSixteenKernel :=
  if hi : i.val < r.val then rankFiveLineTransvection ⟨i.val, by omega⟩ else 1

/-- The additive formula for an active lift on the kernel. -/
private theorem rankSixLineAction_toAdd (r : Fin 4) (i : Fin 6) (hi : i.val < r.val)
    (z : ElementaryFrattiniSixteenKernel) :
    (rankSixLineAction r i z).toAdd =
      z.toAdd + Pi.single 0 (z.toAdd (rankSixLineCoordinate r i hi)) := by
  rw [rankSixLineAction, dite_eq_left hi]
  rfl

/-- A passive lift acts trivially. -/
private theorem rankSixLineAction_passive (r : Fin 4) (i : Fin 6) (hi : ¬ i.val < r.val) :
    rankSixLineAction r i = 1 := by
  rw [rankSixLineAction, dite_eq_right hi]

private theorem rankSixLineAction_fixed_iff (r : Fin 4) (i : Fin 6) (hi : i.val < r.val)
    (z : ElementaryFrattiniSixteenKernel) :
    rankSixLineAction r i z = z ↔ z.toAdd (rankSixLineCoordinate r i hi) = 0 := by
  constructor
  · intro h
    have hz := congrArg (fun w : ElementaryFrattiniSixteenKernel => w.toAdd 0) h
    change (rankSixLineAction r i z).toAdd 0 = z.toAdd 0 at hz
    rw [rankSixLineAction_toAdd r i hi, Pi.add_apply, Pi.single_eq_same] at hz
    exact add_left_cancel (hz.trans (add_zero _).symm)
  · intro h
    apply Multiplicative.toAdd.injective
    rw [rankSixLineAction_toAdd r i hi, h]
    simp

/-- A marked rank-six extension with the canonical line action. -/
private def RankSixLineActionChart (r : Fin 4) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension ElementaryFrattiniSixteenKernel P RankSixLineQuotient) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ i, S.conjAct (x i) = rankSixLineAction r i

private theorem rankSix_squares_in_kernel {E : Type*} [Group E]
    (S : GroupExtension ElementaryFrattiniSixteenKernel E RankSixLineQuotient) (x : E) :
    ∃ a : ElementaryFrattiniSixteenKernel, x ^ 2 = S.inl a := by
  have hk : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, rankFiveBinarySquare]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨a, ha.symm⟩

private theorem exists_rankSix_normalized_line_lifts {E : Type*} [Group E]
    (r : Fin 4) (S : GroupExtension ElementaryFrattiniSixteenKernel E RankSixLineQuotient)
    (x : Fin 6 → E) (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hx : ∀ i, S.conjAct (x i) = rankSixLineAction r i) :
    ∃ y : Fin 6 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = rankSixLineAction r i) ∧
      ∀ i j : Fin 6, i.val < r.val → ¬ j.val < r.val →
        ∃ b : ElementaryFrattiniSixteenKernel, b.toAdd 0 = 0 ∧
          y j * y i = S.inl b * (y i * y j) := by
  classical
  have hsw (j : Fin 6) : ∃ c : ElementaryFrattiniSixteenKernel,
      ∀ i : Fin 6, i.val < r.val →
        ∃ b : ElementaryFrattiniSixteenKernel, b.toAdd 0 = 0 ∧
          (S.inl c * x j) * x i = S.inl b * (x i * (S.inl c * x j)) := by
    choose b hb using fun i : Fin 6 => chart_swap S (x i) (x j)
    let c : ElementaryFrattiniSixteenKernel := Multiplicative.ofAdd fun k : Fin 4 =>
      (b ⟨k.val - 1, by omega⟩).toAdd 0
    refine ⟨c, fun i hi => ⟨c * (rankSixLineAction r i c)⁻¹ * b i, ?_, ?_⟩⟩
    · have hc : c.toAdd (rankSixLineCoordinate r i hi) = (b i).toAdd 0 := by
        rfl
      change c.toAdd 0 + (-(rankSixLineAction r i c).toAdd 0) + (b i).toAdd 0 = 0
      rw [rankSixLineAction_toAdd r i hi, Pi.add_apply, Pi.single_eq_same, hc]
      abel
    · exact change_activeSwap S (x i) (x j) _ (hx i) (b i) c (hb i)
  choose c hc using hsw
  let y (i : Fin 6) := if i.val < r.val then x i else S.inl (c i) * x i
  have hy (i : Fin 6) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : i.val < r.val <;> simp [y, hi, S.rightHom_inl]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y hy hbij, ?_, ?_⟩
  · intro i
    calc
      S.conjAct (y i) = S.conjAct (x i) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy i]
      _ = rankSixLineAction r i := hx i
  · intro i j hi hj
    simpa only [y, ite_eq_left hi, ite_eq_right hj] using hc j i hi

private def rankSixSquareCode (r : Fin 4) (i : Fin 6) (a : ElementaryFrattiniSixteenKernel) : Prop :=
  if hi : i.val < r.val then a.toAdd (rankSixLineCoordinate r i hi) = 0
  else rankFiveCommonFixed r a

private def rankSixSwapCode (r : Fin 4) (p : ElementarySwapPosition (Fin 6))
    (b : ElementaryFrattiniSixteenKernel) : Prop :=
  if hi : p.val.1.val < r.val then
    if p.val.2.val < r.val then True
    else b.toAdd 0 = 0 ∧ b.toAdd (rankSixLineCoordinate r p.val.1 hi) = 0
  else rankFiveCommonFixed r b

private instance (r : Fin 4) (i : Fin 6) (a : ElementaryFrattiniSixteenKernel) :
    Decidable (rankSixSquareCode r i a) := by
  unfold rankSixSquareCode rankFiveCommonFixed
  infer_instance

private instance (r : Fin 4) (p : ElementarySwapPosition (Fin 6)) (a : ElementaryFrattiniSixteenKernel) :
    Decidable (rankSixSwapCode r p a) := by
  unfold rankSixSwapCode rankFiveCommonFixed
  infer_instance

private theorem rankSix_common_fixed_of_action (r : Fin 4) (a : ElementaryFrattiniSixteenKernel)
    (h : ∀ i : Fin 6, i.val < r.val → rankSixLineAction r i a = a) :
    rankFiveCommonFixed r a := by
  intro i hi
  let j : Fin 6 := ⟨i.val, by omega⟩
  exact (rankSixLineAction_fixed_iff r j hi a).mp (h j hi)

private theorem rankSix_line_data_budget (r : Fin 4) (hr : r = 2 ∨ r = 3) :
    ((∏ i : Fin 6, Nat.card {a : ElementaryFrattiniSixteenKernel // rankSixSquareCode r i a}) *
      ∏ p : ElementarySwapPosition (Fin 6), Nat.card {b : ElementaryFrattiniSixteenKernel // rankSixSwapCode r p b}) ≤
        if r = 2 then 2 ^ 46 else 2 ^ 45 := by
  simp only [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ k : Fin 4, k = 2 ∨ k = 3 →
    ((∏ i : Fin 6, Fintype.card {a : ElementaryFrattiniSixteenKernel // rankSixSquareCode k i a}) *
      ∏ p : ElementarySwapPosition (Fin 6), Fintype.card {b : ElementaryFrattiniSixteenKernel // rankSixSwapCode k p b}) ≤
        if k = 2 then 2 ^ 46 else 2 ^ 45) r hr

/-- The two-active and three-active rank-six charts use at most forty-six
and forty-five bits of extension data, respectively. -/
private theorem gWith_rank_six_line_action_chart_le (r : Fin 4) (hr : r = 2 ∨ r = 3) (n : ℕ) :
    gWith (RankSixLineActionChart r) n ≤ if r = 2 then 2 ^ 46 else 2 ^ 45 := by
  let A (i : Fin 6) : Set ElementaryFrattiniSixteenKernel := {a | rankSixSquareCode r i a}
  let B (p : ElementarySwapPosition (Fin 6)) : Set ElementaryFrattiniSixteenKernel := {b | rankSixSwapCode r p b}
  apply le_trans _ (rankSix_line_data_budget r hr)
  apply gWith_elementary_extension_chart_le (Q := RankSixLineQuotient)
    (RankSixLineActionChart r) n (rankSixLineAction r) A B
  intro E _ hE
  obtain ⟨S, x, hbij, hx⟩ := hE
  obtain ⟨y, hbij', hy, hsw⟩ := exists_rankSix_normalized_line_lifts r S x hbij hx
  choose a ha using fun i : Fin 6 => rankSix_squares_in_kernel S (y i)
  have hpass (i : Fin 6) (hi : ¬ i.val < r.val) : S.conjAct (y i) = 1 :=
    (hy i).trans (rankSixLineAction_passive r i hi)
  refine ⟨S, y, hbij', hy, fun i => ?_, fun p => ?_⟩
  · refine ⟨⟨a i, ?_⟩, ha i⟩
    change rankSixSquareCode r i (a i)
    by_cases hi : i.val < r.val
    · rw [rankSixSquareCode, dite_eq_left hi]
      apply (rankSixLineAction_fixed_iff r i hi (a i)).mp
      rw [← hy i]
      exact fixed_square_of_active_lift S (y i) (a i) (ha i)
    · rw [rankSixSquareCode, dite_eq_right hi]
      apply rankSix_common_fixed_of_action
      intro j hj
      obtain ⟨b, hb⟩ := chart_swap S (y j) (y i)
      have h := activePairRelation_of_lifts S (y j) (y i) _ (hy j)
        (hpass i hi) (a i) b (ha i) hb
      change rankSixLineAction r j (a i) * (a i)⁻¹ * b ^ 2 = 1 at h
      rwa [rankFiveBinarySquare, mul_one, mul_inv_eq_one] at h
  · let i := p.val.1
    let j := p.val.2
    by_cases hi : i.val < r.val
    · by_cases hj : j.val < r.val
      · obtain ⟨b, hb⟩ := chart_swap S (y i) (y j)
        refine ⟨⟨b, ?_⟩, hb⟩
        change rankSixSwapCode r p b
        change p.val.1.val < r.val at hi
        change p.val.2.val < r.val at hj
        simp only [rankSixSwapCode, dite_eq_left hi, ite_eq_left hj]
      · obtain ⟨b, hb0, hb⟩ := hsw i j hi hj
        have hfix : S.conjAct (y j) (a i) = a i := by
          rw [hpass j hj, MulAut.one_apply]
        have hs := activeSwap_fixed_of_fixed_square S (y i) (y j) (a i) b (ha i) hfix hb
          (rankFiveBinarySquare b)
        rw [hy i] at hs
        refine ⟨⟨b, ?_⟩, hb⟩
        change rankSixSwapCode r p b
        change p.val.1.val < r.val at hi
        change ¬ p.val.2.val < r.val at hj
        rw [rankSixSwapCode, dite_eq_left hi, ite_eq_right hj]
        exact ⟨hb0, (rankSixLineAction_fixed_iff r i hi b).mp hs⟩
    · have hj : ¬ j.val < r.val := by
        have hlt : i.val < j.val := p.property
        omega
      obtain ⟨b, hb⟩ := chart_swap S (y i) (y j)
      refine ⟨⟨b, ?_⟩, hb⟩
      change rankSixSwapCode r p b
      rw [rankSixSwapCode, dite_eq_right hi]
      apply rankSix_common_fixed_of_action
      intro k _
      rw [← hy k]
      exact fixed_swap_of_passive_lifts S (y k) (y i) (y j) (hpass i hi) (hpass j hj) b hb


local notation "𝔽₂" => ZMod 2

private abbrev KernelSpace := Fin 4 → 𝔽₂
private abbrev QuotientSpace := Fin 6 → 𝔽₂

private theorem rank_six_line_action_linear_data
    (φ : RankSixLineQuotient →* MulAut ElementaryFrattiniSixteenKernel)
    (u : KernelSpace) (hu : u ≠ 0)
    (hD : ∀ q : RankSixLineQuotient,
      LinearMap.range (elementarySixteenDeviation (φ q)) ≤ Submodule.span 𝔽₂ {u} ∧
        elementarySixteenDeviation (φ q) u = 0) :
    ∃ (f : KernelSpace →ₗ[𝔽₂] 𝔽₂) (F : QuotientSpace →ₗ[𝔽₂] Module.Dual 𝔽₂ KernelSpace),
      f u = 1 ∧ (∀ q, F q u = 0) ∧
      (∀ q v, elementarySixteenDeviation (φ (Multiplicative.ofAdd q)) v = F q v • u) ∧
        Nat.card φ.range = 2 ^ Module.finrank 𝔽₂ F.range := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcoord : ∃ j : Fin 4, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j, hj⟩ := hcoord
  let f : KernelSpace →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj j
  have hf : f u = 1 := (by decide : ∀ z : 𝔽₂, z ≠ 0 → z = 1) (u j) hj
  let D (q : RankSixLineQuotient) := elementarySixteenDeviation (φ q)
  let T (q : RankSixLineQuotient) := elementarySixteenLinearAction (φ q)
  have hd (q : RankSixLineQuotient) (v : KernelSpace) : D q v = f (D q v) • u := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hD q).1 ⟨v, rfl⟩)
    rw [← hc, map_smul, hf, smul_eq_mul, mul_one]
  have ht (q : RankSixLineQuotient) (v : KernelSpace) : T q v = D q v + v := by
    change T q v = T q v - v + v
    rw [sub_add_cancel]
  have hmul (q q' : RankSixLineQuotient) (v : KernelSpace) :
      T (q * q') v = T q (T q' v) := by
    change elementarySixteenLinearAction (φ (q * q')) v = _
    rw [map_mul]
    rfl
  have hprod (q q' : RankSixLineQuotient) (v : KernelSpace) : D q (D q' v) = 0 := by
    rw [hd q' v, map_smul, show D q u = 0 from (hD q).2, smul_zero]
  have hadd (q q' : RankSixLineQuotient) (v : KernelSpace) :
      D (q * q') v = D q v + D q' v := by
    change T (q * q') v - v = _
    rw [hmul, ht q' v, map_add, ht q (D q' v), hprod, zero_add, ht q v]
    abel
  have hone (v : KernelSpace) : D 1 v = 0 := by
    change elementarySixteenLinearAction (φ 1) v - v = 0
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
  let e (a : φ.range) : F.range := ⟨f.comp (elementarySixteenDeviation a.val), by
    obtain ⟨q, hq⟩ := a.property
    refine ⟨q.toAdd, ?_⟩
    change f.comp (D q) = _
    rw [show D q = elementarySixteenDeviation a.val from congrArg elementarySixteenDeviation hq]⟩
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
    change f (elementarySixteenDeviation a.val z.toAdd) =
      f (elementarySixteenDeviation b.val z.toAdd) at hv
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

/-- A nontrivial common-image-line Frattini action admits one of the two
canonical rank-six markings. -/
private theorem exists_rankSixLineActionChart_of_common_image_line (P : FiniteGrp.{0})
    (hP : IsPGroup 2 P) (S : GroupExtension ElementaryFrattiniSixteenKernel P RankSixLineQuotient)
    (hΦ : S.inl.range = frattini P) (hne : S.quotientActionOfCommKernel ≠ 1)
    (u : ElementaryFrattiniSixteenSpace) (hu : u ≠ 0)
    (hD : ∀ q : RankSixLineQuotient,
      LinearMap.range (elementarySixteenDeviation (S.quotientActionOfCommKernel q)) ≤
        Submodule.span (ZMod 2) {u} ∧
      elementarySixteenDeviation (S.quotientActionOfCommKernel q) u = 0) :
    ∃ r : Fin 4, (r = 2 ∨ r = 3) ∧ RankSixLineActionChart r P := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ := S.quotientActionOfCommKernel
  obtain ⟨f, F, hf, hFu, hDF, hcard⟩ := rank_six_line_action_linear_data φ u hu hD
  let : Module.Free 𝔽₂ F.range := Module.Free.of_divisionRing 𝔽₂ F.range
  let d := Module.finrank 𝔽₂ F.range
  let b : Module.Basis (Fin d) 𝔽₂ F.range := Module.finBasis 𝔽₂ F.range
  have hWu (w : F.range) : w.val u = 0 := by
    obtain ⟨v, hv⟩ := w.property
    rw [← hv]
    exact hFu v
  obtain ⟨hdK, eN, huN, hN⟩ :=
    exists_rankFive_line_kernel_coordinates F.range b u hWu f hf
  let r : Fin 4 := ⟨d, by omega⟩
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
    apply elementary_frattini_action_card_ne_two hP S hΦ rankFiveBinarySquare rankFiveBinarySquare
    change Nat.card φ.range = 2
    rw [hdCard, h, pow_one]
  have hd23 : d = 2 ∨ d = 3 := by omega
  have hr23 : r = 2 ∨ r = 3 := hd23.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  let qCoord : QuotientSpace →ₗ[𝔽₂] (Fin d → 𝔽₂) :=
    b.equivFun.toLinearMap.comp F.rangeRestrict
  have hqSurj : Function.Surjective qCoord := by
    intro z
    obtain ⟨q, hq⟩ := (b.equivFun.symm z).property
    refine ⟨q, ?_⟩
    change b.equivFun (F.rangeRestrict q) = z
    rw [show F.rangeRestrict q = b.equivFun.symm z from Subtype.ext hq, b.equivFun.apply_symm_apply]
  obtain ⟨hdQ, eL, hL⟩ := Higman.exists_binary_coordinate_equiv_of_surjective
    (show Module.finrank 𝔽₂ QuotientSpace = 6 by simp [QuotientSpace]) qCoord hqSurj
  let eK : ElementaryFrattiniSixteenKernel ≃* ElementaryFrattiniSixteenKernel := eN.toAddEquiv.toMultiplicative
  let eQ : RankSixLineQuotient ≃* RankSixLineQuotient := eL.toAddEquiv.toMultiplicative
  choose x hx using fun i : Fin 6 =>
    S.rightHom_surjective (eQ.symm (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient (changeKernel eK.symm S) eQ
  have hT (i : Fin 6) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change eQ (S.rightHom (x i)) = _
    rw [hx i, eQ.apply_symm_apply]
  have hread (i : Fin 6) (j : Fin d) :
      b.equivFun (F.rangeRestrict (eL.symm (Pi.single i 1))) j =
        (Pi.single i (1 : 𝔽₂) : QuotientSpace) (Fin.castLE hdQ j) := by
    change qCoord (eL.symm (Pi.single i 1)) j = _
    rw [hL, eL.apply_symm_apply]
  have hactive (i : Fin 6) (hi : i.val < r.val) (v : KernelSpace) :
      F (eL.symm (Pi.single i 1)) v = eN v (rankSixLineCoordinate r i hi) := by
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
  have hpassive (i : Fin 6) (hi : ¬ i.val < r.val) :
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
  have hconj (i : Fin 6) (z : ElementaryFrattiniSixteenKernel) :
      T.conjAct (x i) z = eK (S.conjAct (x i) (eK.symm z)) := by
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change x i * S.inl (eK.symm z) * (x i)⁻¹ =
      S.inl (eK.symm (eK (S.conjAct (x i) (eK.symm z))))
    rw [eK.symm_apply_apply, S.inl_conjAct_comm]
  have hformula (i : Fin 6) (z : ElementaryFrattiniSixteenKernel) :
      (T.conjAct (x i) z).toAdd =
        F (eL.symm (Pi.single i 1)) (eN.symm z.toAdd) • (Pi.single 0 1 : KernelSpace) +
          z.toAdd := by
    have hφ : S.conjAct (x i) = φ (Multiplicative.ofAdd (eL.symm (Pi.single i 1))) := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx i]
      rfl
    rw [hconj, hφ]
    let q : RankSixLineQuotient := Multiplicative.ofAdd (eL.symm (Pi.single i 1))
    let v := eN.symm z.toAdd
    change eN (elementarySixteenLinearAction (φ q) v) = F q.toAdd v • _ + _
    have hlin : elementarySixteenLinearAction (φ q) v =
        elementarySixteenDeviation (φ q) v + v := by
      change _ = elementarySixteenLinearAction (φ q) v - v + v
      rw [sub_add_cancel]
    have hdev : elementarySixteenDeviation (φ q) v = F q.toAdd v • u :=
      hDF q.toAdd v
    rw [hlin, hdev, map_add, map_smul, huN]
    exact congrArg (fun y => F q.toAdd v • (Pi.single 0 1 : KernelSpace) + y)
      (eN.apply_symm_apply z.toAdd)
  refine ⟨r, hr23, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  apply MulEquiv.ext
  intro z
  apply Multiplicative.toAdd.injective
  rw [hformula]
  by_cases hi : i.val < r.val
  · rw [rankSixLineAction_toAdd r i hi, hactive i hi, eN.apply_symm_apply, ← Pi.single_smul,
      smul_eq_mul, mul_one, add_comm]
  · rw [rankSixLineAction_passive r i hi, MulAut.one_apply, hpassive i hi]
    simp


/-- Rank-six groups with an elementary noncentral Frattini subgroup of order sixteen. -/
def RankSixElementaryNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* ElementaryFrattiniSixteenKernel) ∧
    ¬ frattini P ≤ center P

private theorem rank_six_elementary_frattini_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (hr : RankSixElementaryNoncentralFrattini P) :
    ∃ r : Fin 4, (r = 2 ∨ r = 3) ∧ RankSixLineActionChart r P := by
  obtain ⟨d, ⟨u⟩, hn⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSixLineQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  have hQ (q : RankSixLineQuotient) : q ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    change ((2 : ℕ) • q.toAdd) i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have hact : S.quotientActionOfCommKernel ≠ 1 := by
    intro he
    apply hn
    rw [← hΦ]
    rintro _ ⟨a, rfl⟩
    apply mem_center_iff.mpr
    intro y
    have h : S.conjAct y = 1 := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, he,
        MonoidHom.one_apply]
    have hc := S.inl_conjAct_comm (e := y) (n := a)
    rw [h, MulAut.one_apply] at hc
    exact (eq_mul_inv_iff_mul_eq.mp hc).symm
  obtain ⟨w, hw, hline⟩ := elementary_frattini_sixteen_quotient_action_line hp S hΦ hQ hact
  exact exists_rankSixLineActionChart_of_common_image_line P hp S hΦ hact w hw hline

/-- The raw count for rank-six noncentral elementary Frattini kernels at order 1024. -/
theorem order1024_rank_six_elementary_noncentral_frattini_classes_le :
    gWith RankSixElementaryNoncentralFrattini 1024 ≤ 105553116266496 := by
  let F (i : Fin 2) := RankSixLineActionChart (if i = 0 then 2 else 3)
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankSixElementaryNoncentralFrattini)
    (n := 1024) (fun P hP hr => by
      obtain ⟨i, hi, hchart⟩ := rank_six_elementary_frattini_chart_cover P hP hr
      rcases hi with rfl | rfl
      · exact ⟨0, hchart⟩
      · exact ⟨1, hchart⟩)
  refine h.trans ?_
  rw [Fin.sum_univ_two]
  have h₀ : gWith (F 0) 1024 ≤ 2 ^ 46 :=
    gWith_rank_six_line_action_chart_le 2 (Or.inl rfl) 1024
  have h₁ : gWith (F 1) 1024 ≤ 2 ^ 45 :=
    gWith_rank_six_line_action_chart_le 3 (Or.inr rfl) 1024
  exact (Nat.add_le_add h₀ h₁).trans_eq (by decide)

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_elementary_noncentral_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_elementary_noncentral_frattini_classes_le
