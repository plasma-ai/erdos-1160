module

public import Erdos1160.RankSixFourTwoTwoInversionNormalize
import all Erdos1160.RankSixFourTwoTwoInversionNormalize
import all Erdos1160.RankFiveMixedSixteenInversionCount
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.SingleActiveExtension
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic.Abel

/-!
# Counting rank-six mixed Frattini groups with inversion action

A common change of elementary coordinates marks the active square and the
first four swaps against the active lift. The odd passive square also fixes
the sign of the cyclic coordinate.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₆" => RankSixBinaryQuotient
private abbrev W := Fin 2 → ZMod 2

local instance inversionCountSixteenFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance inversionCountSixteenDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private def frame (r : Fin 6) (w : W) : W :=
  (![![w 0, w 1], ![w 1, w 0], ![w 0, w 0 + w 1], ![w 0 + w 1, w 1],
    ![w 1, w 0 + w 1], ![w 0 + w 1, w 0]] : Fin 6 → W) r

private def inverseFrame (r : Fin 6) : Fin 6 := ![0, 1, 2, 3, 5, 4] r

private def canonical (v : Fin 5 → W) : Prop :=
  (∀ i, (∀ j : Fin 5, j < i → v j = 0) → v i = 0 ∨ v i = ![1, 0]) ∧
  (∀ i, (∀ j : Fin 5, j < i → v j = 0 ∨ v j = ![1, 0]) →
    v i = 0 ∨ v i = ![1, 0] ∨ v i = ![0, 1])

private instance (v : Fin 5 → W) : Decidable (canonical v) := by
  unfold canonical
  infer_instance

private abbrev MarkedCoordinates := {v : Fin 5 → W // canonical v}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem canonicalFrame_exists (v : Fin 5 → W) :
    ∃ r : Fin 6, canonical (fun i => frame r (v i)) :=
  (by decide +kernel : ∀ z : Fin 5 → W, ∃ r : Fin 6, canonical (fun i => frame r (z i))) v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem card_markedCoordinates : Nat.card MarkedCoordinates = 187 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private def adjust (r : Fin 6) (a : N₁₆) : N₁₆ :=
  Multiplicative.ofAdd (a.toAdd.1, frame r a.toAdd.2)

private theorem adjust_inv_left : ∀ r a, adjust (inverseFrame r) (adjust r a) = a := by
  decide +kernel

private theorem adjust_inv_right : ∀ r a, adjust r (adjust (inverseFrame r) a) = a := by
  decide +kernel

private theorem adjust_mul : ∀ r (a b : N₁₆), adjust r (a * b) = adjust r a * adjust r b := by
  decide +kernel

private def adjustAut (r : Fin 6) : MulAut N₁₆ where
  toFun := adjust r
  invFun := adjust (inverseFrame r)
  left_inv := adjust_inv_left r
  right_inv := adjust_inv_right r
  map_mul' := adjust_mul r

private def parity : Fin 6 → ZMod 2 := Pi.single 1 1

private def smallCyclic (i : Fin 6) : ZMod 4 := if i = 1 then 1 else 0

private def squareSet (rare : Bool) (v : MarkedCoordinates) (i : Fin 6) : Set N₁₆ :=
  if i = 0 then {a | a.toAdd.1 = (if rare then 2 else 0) ∧ a.toAdd.2 = v.val 0}
  else {a | (if rare then a.toAdd.1 = smallCyclic i else inversionSixteenParity a = parity i) ∧
    (i = 1 → a.toAdd.2 = 0)}

private def swapSet (v : MarkedCoordinates) (p : ElementarySwapPosition (Fin 6)) : Set N₁₆ :=
  if p.val.1 = 0 then
    if hj : p.val.2.val < 5 then
      {b | inversionSixteenParity b = parity p.val.2 ∧ smallInversionSwap b ∧ b.toAdd.2 = v.val ⟨p.val.2.val, hj⟩}
    else {b | inversionSixteenParity b = parity p.val.2 ∧ smallInversionSwap b}
  else {b | b⁻¹ = b}

private def action (i : Fin 6) : MulAut N₁₆ := if i = 0 then MulEquiv.inv N₁₆ else 1

private def InversionChart (rare : Bool) (v : MarkedCoordinates) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₆) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧ (∀ i, S.conjAct (x i) = action i) ∧
    (∀ i, ∃ a : squareSet rare v i, x i ^ 2 = S.inl a) ∧
    ∀ p : ElementarySwapPosition (Fin 6),
      ∃ b : swapSet v p, x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2)

private def squareBudget (rare : Bool) (i : Fin 6) : ℕ :=
  if i = 0 then 1 else if i = 1 then (if rare then 1 else 2) else (if rare then 4 else 8)

private theorem card_squareSet_le (rare : Bool) (v : MarkedCoordinates) (i : Fin 6) :
    Nat.card (squareSet rare v i) ≤ squareBudget rare i := by
  by_cases h₀ : i = 0
  · simp only [squareSet, squareBudget, ite_eq_left h₀, Nat.card_eq_fintype_card]
    exact (by decide +kernel : ∀ (b : Bool) (w : W), Fintype.card {a : N₁₆ //
      a.toAdd.1 = (if b then 2 else 0) ∧ a.toAdd.2 = w} ≤ 1) rare (v.val 0)
  · simp only [squareSet, ite_eq_right h₀, Nat.card_eq_fintype_card]
    exact (by decide +kernel : ∀ (b : Bool) (j : Fin 6), j ≠ 0 → Fintype.card {a : N₁₆ //
      (if b then a.toAdd.1 = smallCyclic j else inversionSixteenParity a = parity j) ∧
      (j = 1 → a.toAdd.2 = 0)} ≤ squareBudget b j) rare i h₀

private theorem card_swapSet_le (v : MarkedCoordinates) (p : ElementarySwapPosition (Fin 6)) :
    Nat.card (swapSet v p) ≤ if p.val.1 = 0 then (if p.val.2.val < 5 then 1 else 4) else 8 := by
  by_cases hi : p.val.1 = 0
  · by_cases hj : p.val.2.val < 5
    · simp only [swapSet, ite_eq_left hi, dite_eq_left hj, ite_eq_left hj]
      change Nat.card {a : N₁₆ // inversionSixteenParity a = parity p.val.2 ∧
        smallInversionSwap a ∧ a.toAdd.2 = v.val ⟨p.val.2.val, hj⟩} ≤ 1
      rw [Nat.card_eq_fintype_card]
      exact (by decide +kernel : ∀ (z : ZMod 2) (w : W), Fintype.card {a : N₁₆ //
        inversionSixteenParity a = z ∧ smallInversionSwap a ∧ a.toAdd.2 = w} ≤ 1) _ _
    · simp only [swapSet, ite_eq_left hi, dite_eq_right hj, ite_eq_right hj]
      exact (card_small_inversion_swap_fibre (parity p.val.2)).le
  · simp only [swapSet, ite_eq_right hi]
    exact card_inversion_fixed.le

private def inversionBudget (rare : Bool) : ℕ := if rare then 2 ^ 40 else 2 ^ 45

private theorem inversionChart_le (rare : Bool) (v : MarkedCoordinates) (n : ℕ) :
    gWith (InversionChart rare v) n ≤ inversionBudget rare := by
  have h := gWith_elementary_extension_chart_le (InversionChart rare v) n action (squareSet rare v) (swapSet v)
    (fun _ _ h => h)
  have hfit : ((∏ i : Fin 6, squareBudget rare i) *
      ∏ p : ElementarySwapPosition (Fin 6), if p.val.1 = 0 then (if p.val.2.val < 5 then 1 else 4) else 8) ≤
      inversionBudget rare :=
    (by decide +kernel : ∀ b : Bool, ((∏ i : Fin 6, squareBudget b i) *
      ∏ p : ElementarySwapPosition (Fin 6), if p.val.1 = 0 then (if p.val.2.val < 5 then 1 else 4) else 8) ≤
      inversionBudget b) rare
  exact h.trans ((Nat.mul_le_mul (prod_le_prod fun i _ => card_squareSet_le rare v i)
    (prod_le_prod fun p _ => card_swapSet_le v p)).trans hfit)

private theorem liftSwap {P : Type} [Group P] (S : GroupExtension N₁₆ P Q₆) (x y : P) :
    ∃ b : N₁₆, y * x = S.inl b * (x * y) := by
  have hk : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem passive_square_after_change {P : Type} [Group P] (S : GroupExtension N₁₆ P Q₆)
    (y : P) (hy : S.conjAct y = 1) (c a : N₁₆) (ha : y ^ 2 = S.inl a) :
    (S.inl c * y) ^ 2 = S.inl (c ^ 2 * a) := by
  rw [(commute_inl_of_trivial_lift S y hy c).symm.mul_pow, ha, map_mul, map_pow]

private abbrev QSpace := Fin 6 → ZMod 2

private abbrev stdBasis (i : Fin 6) : Q₆ := Multiplicative.ofAdd (Pi.single i 1)

private theorem active_move {E : Type} [Group E] (S : GroupExtension N₁₆ E Q₆) (x : Fin 6 → E)
    (hx : ∀ i, S.rightHom (x i) = stdBasis i) (j : Fin 6) (hj : j ≠ 0) :
    ∃ T : GroupExtension N₁₆ E Q₆, T.inl = S.inl ∧ T.conjAct = S.conjAct ∧
      ∀ i, T.rightHom (if i = 0 then x 0 * x j else x i) = stdBasis i := by
  let f : QSpace →ₗ[ZMod 2] ZMod 2 := LinearMap.proj 0
  let z : QSpace := Pi.single j 1
  have hz : f z = 0 := by
    change (Pi.single j (1 : ZMod 2) : QSpace) 0 = 0
    rw [Pi.single_eq_of_ne hj.symm]
  let L := LinearEquiv.transvection hz
  let e : Q₆ ≃* Q₆ := L.toAddEquiv.toMultiplicative
  let T := remarkExtensionQuotient S e.symm
  refine ⟨T, rfl, remarkExtensionQuotient_conjAct _ _, fun i => ?_⟩
  change e.symm (S.rightHom (if i = 0 then x 0 * x j else x i)) = stdBasis i
  apply e.injective
  rw [e.apply_symm_apply]
  change S.rightHom (if i = 0 then x 0 * x j else x i) =
    Multiplicative.ofAdd (L (Pi.single i 1))
  rw [LinearEquiv.transvection.apply]
  change _ = Multiplicative.ofAdd (Pi.single i 1 + (Pi.single i (1 : ZMod 2) : QSpace) 0 • z)
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl, map_mul, hx, hx, Pi.single_eq_same, one_smul]
    rfl
  · rw [ite_eq_right hi, hx, Pi.single_eq_of_ne (Ne.symm hi), zero_smul, add_zero]

private theorem active_square_cyclic {E : Type} [Group E] (S : GroupExtension N₁₆ E Q₆) (x : E)
    (hx : S.conjAct x = MulEquiv.inv N₁₆) (a : N₁₆) (ha : x ^ 2 = S.inl a) :
    a.toAdd.1 = 0 ∨ a.toAdd.1 = 2 := by
  have hf := fixed_square_of_active_lift S x a ha
  rw [hx] at hf
  exact (by decide +kernel : ∀ b : N₁₆, b⁻¹ = b → b.toAdd.1 = 0 ∨ b.toAdd.1 = 2) a hf

private def ActiveSquareMark {E : Type} [Group E] (S : GroupExtension N₁₆ E Q₆) (x : Fin 6 → E)
    (rare : Bool) : Prop :=
  (∃ a : N₁₆, x 0 ^ 2 = S.inl a ∧ a.toAdd.1 = (if rare then 2 else 0)) ∧
  (rare = true → ∀ i ≠ 0, ∀ a : N₁₆, (x 0 * x i) ^ 2 = S.inl a → a.toAdd.1 = 2)

private theorem marked_active_square {E : Type} [Group E] (S : GroupExtension N₁₆ E Q₆)
    (x : Fin 6 → E) (hx : ∀ i, S.rightHom (x i) = stdBasis i)
    (hxact : S.conjAct (x 0) = MulEquiv.inv N₁₆) (hxpass : ∀ i ≠ 0, S.conjAct (x i) = 1)
    (hodd : ∃ a : N₁₆, x 1 ^ 2 = S.inl a ∧ specialOdd a)
    (hsq : ∀ i ≠ 0, ∃ a : N₁₆, x i ^ 2 = S.inl a ∧ inversionSixteenParity a = parity i) :
    ∃ (rare : Bool) (T : GroupExtension N₁₆ E Q₆) (y : Fin 6 → E),
      (∀ i, T.rightHom (y i) = stdBasis i) ∧ T.conjAct (y 0) = MulEquiv.inv N₁₆ ∧
      (∀ i ≠ 0, T.conjAct (y i) = 1) ∧ (∃ a : N₁₆, y 1 ^ 2 = T.inl a ∧ specialOdd a) ∧
      (∀ i ≠ 0, ∃ a : N₁₆, y i ^ 2 = T.inl a ∧ inversionSixteenParity a = parity i) ∧
      ActiveSquareMark T y rare := by
  obtain ⟨a₀, ha₀⟩ := rankSix_lift_square_exists S (x 0)
  rcases active_square_cyclic S (x 0) hxact a₀ ha₀ with he | he
  · exact ⟨false, S, x, hx, hxact, hxpass, hodd, hsq, ⟨a₀, ha₀, he⟩, fun hfalse => Bool.noConfusion hfalse⟩
  by_cases h : ∃ j ≠ 0, ∃ a : N₁₆, (x 0 * x j) ^ 2 = S.inl a ∧ a.toAdd.1 = 0
  · obtain ⟨j, hj, a, ha, he'⟩ := h
    obtain ⟨T, hinl, hact, hT⟩ := active_move S x hx j hj
    let y (i : Fin 6) := if i = 0 then x 0 * x j else x i
    refine ⟨false, T, y, hT, ?_, ?_, ?_, ?_, ⟨a, ?_, he'⟩, fun hfalse => Bool.noConfusion hfalse⟩
    · simp only [y, ite_true, hact, map_mul, hxact, hxpass j hj, mul_one]
    · intro i hi
      simpa only [y, ite_eq_right hi, hact] using hxpass i hi
    · simpa only [y, ite_eq_right (by decide : (1 : Fin 6) ≠ 0), hinl] using hodd
    · intro i hi
      simpa only [y, ite_eq_right hi, hinl] using hsq i hi
    · simpa only [y, ite_true, hinl] using ha
  · refine ⟨true, S, x, hx, hxact, hxpass, hodd, hsq, ⟨a₀, ha₀, he⟩, fun _ i hi a ha => ?_⟩
    have hx' : S.conjAct (x 0 * x i) = MulEquiv.inv N₁₆ := by
      rw [map_mul, hxact, hxpass i hi, mul_one]
    exact (active_square_cyclic S _ hx' a ha).resolve_left fun hz => h ⟨i, hi, a, ha, hz⟩

private theorem active_product_square {E : Type} [Group E] (S : GroupExtension N₁₆ E Q₆)
    (x y : E) (hx : S.conjAct x = MulEquiv.inv N₁₆) (a c b : N₁₆)
    (ha : x ^ 2 = S.inl a) (hc : y ^ 2 = S.inl c) (hb : y * x = S.inl b * (x * y)) :
    (x * y) ^ 2 = S.inl (b⁻¹ * (a * c)) := by
  have hcomm := S.inl_conjAct_comm (e := x) (n := b)
  rw [hx] at hcomm
  have hmove : S.inl b⁻¹ * x = x * S.inl b := eq_mul_inv_iff_mul_eq.mp hcomm
  calc
    (x * y) ^ 2 = x * (y * x) * y := by simp only [pow_two, mul_assoc]
    _ = x * (S.inl b * (x * y)) * y := by rw [hb]
    _ = (x * S.inl b) * (x * y) * y := by simp only [mul_assoc]
    _ = S.inl b⁻¹ * (x ^ 2 * y ^ 2) := by rw [← hmove]; simp only [pow_two, mul_assoc]
    _ = S.inl (b⁻¹ * (a * c)) := by rw [ha, hc, map_mul, map_mul]

private theorem card_smallCyclic_of_read (i : Fin 6) (b : N₁₆)
    (hb : smallInversionSwap b) (hpar : inversionSixteenParity b = parity i) :
    b.toAdd.1 = smallCyclic i :=
  (by decide +kernel : ∀ (j : Fin 6) (c : N₁₆), smallInversionSwap c →
    inversionSixteenParity c = parity j → c.toAdd.1 = smallCyclic j) i b hb hpar

private theorem inversionChart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (h : RankSixMixedSixteenInvertingFrattini P) :
    ∃ (rare : Bool) (v : MarkedCoordinates), InversionChart rare v P := by
  classical
  obtain ⟨S, x, hx, hactive, hpassive, hodd, hsq⟩ := rankSix_invertingFrattini_marked_lifts P hP h
  obtain ⟨rare, T, x, hx, hactive, hpassive, ⟨a₁, ha₁, _, hwa₁⟩, hsq, ⟨a₀, ha₀, hca₀⟩, hrare⟩ :=
    marked_active_square S x hx hactive hpassive hodd hsq
  choose a ha hpa using hsq
  choose b hb using fun i : Fin 6 => liftSwap T (x 0) (x i)
  choose c hc using fun i => square_translate_has_small_inversion_swap (b i)
  let d (i : Fin 6) := c i ^ 2 * b i
  let y (i : Fin 6) := if i = 0 then x 0 else T.inl (c i) * x i
  have hy₀ : y 0 = x 0 := by simp [y]
  have hy (i : Fin 6) : T.rightHom (y i) = stdBasis i := by
    by_cases hi : i = 0
    · subst i
      rw [hy₀, hx]
    · change T.rightHom (if i = 0 then x 0 else T.inl (c i) * x i) = _
      rw [ite_eq_right hi, map_mul, T.rightHom_inl, one_mul, hx]
  have hyact : T.conjAct (y 0) = MulEquiv.inv N₁₆ := by rwa [hy₀]
  have hypass (i : Fin 6) (hi : i ≠ 0) : T.conjAct (y i) = 1 := by
    have ht := hpassive i hi
    rw [T.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx i] at ht
    rw [T.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy i]
    exact ht
  have hyswap (i : Fin 6) (hi : i ≠ 0) :
      y i * y 0 = T.inl (d i) * (y 0 * y i) := by
    have he := change_activeSwap T (x 0) (x i) (MulEquiv.inv N₁₆) hactive (b i) (c i) (hb i)
    change T.inl (c i) * x i * x 0 =
      T.inl (c i * ((c i)⁻¹)⁻¹ * b i) * (x 0 * (T.inl (c i) * x i)) at he
    simpa only [y, d, ite_eq_right hi, ite_true, inv_inv, pow_two] using he
  let e (i : Fin 6) (hi : i ≠ 0) := c i ^ 2 * a i hi
  have hysq (i : Fin 6) (hi : i ≠ 0) : y i ^ 2 = T.inl (e i hi) := by
    simpa only [y, e, ite_eq_right hi] using passive_square_after_change T (x i) (hpassive i hi) (c i) (a i hi) (ha i hi)
  have hye (i : Fin 6) (hi : i ≠ 0) : inversionSixteenParity (e i hi) = parity i :=
    (square_translate_inversion_parity _ _).trans (hpa i hi)
  have hdp (i : Fin 6) (hi : i ≠ 0) : inversionSixteenParity (d i) = parity i := by
    have hpair := activePairRelation_of_lifts T (y 0) (y i) (MulEquiv.inv N₁₆) hyact
      (hypass i hi) (e i hi) (d i) (hysq i hi) (hyswap i hi)
    have hrel : (e i hi)⁻¹ * (e i hi)⁻¹ * (d i) ^ 2 = 1 := hpair
    exact (inversion_pair_has_equal_parity _ _ hrel).symm.trans (hye i hi)
  have hes (i : Fin 6) (hi : i ≠ 0) (hr : rare = true) : (e i hi).toAdd.1 = smallCyclic i := by
    have hprod := active_product_square T (x 0) (x i) hactive a₀ (a i hi) (b i) ha₀ (ha i hi) (hb i)
    have hcyc := hrare hr i hi _ hprod
    change -(b i).toAdd.1 + (a₀.toAdd.1 + (a i hi).toAdd.1) = 2 at hcyc
    have hz : a₀.toAdd.1 = 2 := by simpa only [ite_eq_left hr] using hca₀
    rw [hz] at hcyc
    have heq : (a i hi).toAdd.1 + (2 - (b i).toAdd.1) = (b i).toAdd.1 + (2 - (b i).toAdd.1) := by
      calc
        _ = -(b i).toAdd.1 + (2 + (a i hi).toAdd.1) := by abel
        _ = 2 := hcyc
        _ = _ := by abel
    have hcoord : (e i hi).toAdd.1 = (d i).toAdd.1 :=
      congrArg (fun k : ZMod 4 => ((c i) ^ 2).toAdd.1 + k) (add_right_cancel heq)
    exact hcoord.trans (card_smallCyclic_of_read i (d i) (hc i) (hdp i hi))
  have hoddW (i : Fin 6) (hi : i ≠ 0) (h₁ : i = 1) : (e i hi).toAdd.2 = 0 := by
    subst i
    have haeq : a 1 hi = a₁ := T.inl_injective ((ha 1 hi).symm.trans ha₁)
    have hant : specialOdd (a 1 hi) := ⟨by simpa [parity] using hpa 1 hi, haeq.symm ▸ hwa₁⟩
    exact (special_odd_square_translate (c 1) (a 1 hi) hant).2
  let w (i : Fin 5) : W := if i = 0 then a₀.toAdd.2 else (d (Fin.castLE (by decide) i)).toAdd.2
  obtain ⟨r, hr⟩ := canonicalFrame_exists w
  let v : MarkedCoordinates := ⟨fun i => frame r (w i), hr⟩
  let u := adjustAut r
  let U := changeKernel u.symm T
  have hU (z : N₁₆) : U.inl (u z) = T.inl z := by
    change T.inl (u.symm (u z)) = T.inl z
    rw [u.symm_apply_apply]
  have hUact : U.conjAct (y 0) = MulEquiv.inv N₁₆ :=
    (rankSix_changeKernel_inversion_action T u (y 0) (Or.inr hyact)).trans hyact
  have hUpass (i : Fin 6) (hi : i ≠ 0) : U.conjAct (y i) = 1 :=
    (rankSix_changeKernel_inversion_action T u (y i) (Or.inl (hypass i hi))).trans (hypass i hi)
  refine ⟨rare, v, U, y, elementaryExtensionWord_bijective_of_binary_lifts U y hy, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      simpa only [action, ite_true] using hUact
    · simpa only [action, ite_eq_right hi] using hUpass i hi
  · intro i
    by_cases hi : i = 0
    · subst i
      have hmark : (u a₀).toAdd.2 = v.val 0 := by
        change frame r a₀.toAdd.2 = frame r (w 0)
        rfl
      refine ⟨⟨u a₀, ?_⟩, ?_⟩
      · rw [squareSet, ite_eq_left rfl]
        exact ⟨hca₀, hmark⟩
      · rw [hy₀, hU]
        exact ha₀
    · refine ⟨⟨u (e i hi), ?_⟩, (hysq i hi).trans (hU _).symm⟩
      simp only [squareSet, ite_eq_right hi, Set.mem_ofPred_eq]
      refine ⟨?_, fun h₁ => ?_⟩
      · by_cases hm : rare = true
        · rw [ite_eq_left hm]
          exact hes i hi hm
        · rw [ite_eq_right hm]
          exact hye i hi
      · change frame r (e i hi).toAdd.2 = 0
        rw [hoddW i hi h₁]
        exact (by decide +kernel : ∀ j : Fin 6, frame j 0 = 0) r
  · intro p
    have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
    by_cases hi : p.val.1 = 0
    · refine ⟨⟨u (d p.val.2), ?_⟩, ?_⟩
      · by_cases hm : p.val.2.val < 5
        · simp only [swapSet, ite_eq_left hi, dite_eq_left hm, Set.mem_ofPred_eq]
          refine ⟨hdp p.val.2 hj, hc p.val.2, ?_⟩
          have hj' : (⟨p.val.2.val, hm⟩ : Fin 5) ≠ 0 := fun h =>
            hj (Fin.ext (congrArg (fun j : Fin 5 => j.val) h))
          change frame r (d p.val.2).toAdd.2 = frame r (w ⟨p.val.2.val, hm⟩)
          have hcast : Fin.castLE (by decide : 5 ≤ 6) (⟨p.val.2.val, hm⟩ : Fin 5) = p.val.2 :=
            Fin.ext rfl
          simp only [w, ite_eq_right hj', hcast]
        · simp only [swapSet, ite_eq_left hi, dite_eq_right hm, Set.mem_ofPred_eq]
          exact ⟨hdp p.val.2 hj, hc p.val.2⟩
      · rw [hU]
        simpa only [hi] using hyswap p.val.2 hj
    · obtain ⟨s, hs⟩ := liftSwap U (y p.val.1) (y p.val.2)
      have hf := fixed_swap_of_passive_lifts U (y 0) (y p.val.1) (y p.val.2)
        (hUpass p.val.1 hi) (hUpass p.val.2 hj) s hs
      rw [hUact] at hf
      change s⁻¹ = s at hf
      exact ⟨⟨s, by simpa only [swapSet, ite_eq_right hi, Set.mem_ofPred_eq] using hf⟩, hs⟩

private theorem gWith_inversion_mode_le (rare : Bool) :
    gWith (fun P => ∃ v, InversionChart rare v P) 1024 ≤ 187 * inversionBudget rare := by
  have h := Higman.gWith_le_sum_of_order_cover (InversionChart rare) (n := 1024) (fun _ _ he => he)
  calc
    _ ≤ ∑ v : MarkedCoordinates, gWith (InversionChart rare v) 1024 := h
    _ ≤ ∑ _v : MarkedCoordinates, inversionBudget rare :=
      sum_le_sum fun v _ => inversionChart_le rare v 1024
    _ = _ := by
      rw [sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_markedCoordinates, nsmul_eq_mul]
      rfl

/-- The rank-six mixed Frattini groups with inversion action. -/
theorem order1024_rank_six_mixed_sixteen_inverting_frattini_le :
    gWith RankSixMixedSixteenInvertingFrattini 1024 ≤ 6785086255005696 := by
  have h := Higman.gWith_le_sum_of_order_cover (fun rare : Bool => fun P => ∃ v, InversionChart rare v P)
    (n := 1024) (P := RankSixMixedSixteenInvertingFrattini) inversionChart_cover
  refine h.trans ((sum_le_sum fun rare _ => gWith_inversion_mode_le rare).trans ?_)
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_mixed_sixteen_inverting_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_mixed_sixteen_inverting_frattini_le
