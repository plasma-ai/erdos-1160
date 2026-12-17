module

public import Erdos1160.RankSevenFrattiniAction
public import Erdos1160.RankSixInversionParityNormalize
import all Erdos1160.RankSixInversionParityCount
import all Erdos1160.RankSixInversionParityNormalize
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.SingleActiveExtension
import Mathlib.LinearAlgebra.Pi

/-!
# Inversion charts for rank-seven mixed Frattini kernels

A prescribed passive square parity leaves four square choices and two
normalized swap choices. A binary basis change gives two parity patterns.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N₈" => InversionMixedKernelEight
local notation "Q₇" => RankSevenBinaryQuotient

local instance : Fintype N₈ := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance : DecidableEq N₈ := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem rankSevenInversionSquareAfterTranslate {E : Type*} [Group E]
    (S : GroupExtension InversionMixedKernelEight E RankSevenBinaryQuotient)
    (y : E) (hy : S.conjAct y = 1) (c a : InversionMixedKernelEight) (ha : y ^ 2 = S.inl a) :
    (S.inl c * y) ^ 2 = S.inl (c ^ 2 * a) := by
  rw [(commute_inl_of_trivial_lift S y hy c).symm.mul_pow, ha, map_mul, map_pow]

private theorem rankSevenMixedInversionPrescribed_le
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (parity : Fin 7 → ZMod 2)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension InversionMixedKernelEight E RankSevenBinaryQuotient) (x : Fin 7 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = MulEquiv.inv InversionMixedKernelEight ∧
        (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
        ∀ i ≠ 0, ∃ a : InversionMixedKernelEight, x i ^ 2 = S.inl a ∧ inversionMixedParity a = parity i) :
    gWith P n ≤ 2 ^ 50 := by
  classical
  let N := InversionMixedKernelEight
  let α : MulAut N := MulEquiv.inv N
  let Fixed : Set N := {b | b⁻¹ = b}
  let A (i : Fin 7) : Set N := if i = 0 then Fixed else {a | inversionMixedParity a = parity i}
  let B (p : ElementarySwapPosition (Fin 7)) : Set N :=
    if p.val.1 = 0 then {b | inversionMixedParity b = parity p.val.2 ∧ smallInversionSwap b} else Fixed
  let action (i : Fin 7) : MulAut N := if i = 0 then α else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactive, hpassive, hsq⟩ := hP E hE hPE
    have swaps (v w : E) : ∃ b : N, w * v = S.inl b * (v * w) := by
      have hk : w * v * (v * w)⁻¹ ∈ S.rightHom.ker := by
        change S.rightHom (w * v * (v * w)⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [mul_comm (S.rightHom w) (S.rightHom v), mul_inv_cancel]
      obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩
    have hnormalize (i : Fin 7) (hi : i ≠ 0) : ∃ c b : N,
        (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i)) ∧
        smallInversionSwap b := by
      obtain ⟨b, hb⟩ := swaps (x 0) (x i)
      obtain ⟨c, hc⟩ := square_translate_has_small_inversion_swap b
      refine ⟨c, c ^ 2 * b, ?_, hc⟩
      have hc' := change_activeSwap S (x 0) (x i) α hactive b c hb
      change S.inl c * x i * x 0 =
        S.inl (c * (c⁻¹)⁻¹ * b) * (x 0 * (S.inl c * x i)) at hc'
      simpa only [inv_inv, pow_two] using hc'
    choose c b hb using hnormalize
    let y (i : Fin 7) := if hi : i = 0 then x 0 else S.inl (c i hi) * x i
    have hy0 : y 0 = x 0 := by simp [y]
    have hyactive : S.conjAct (y 0) = α := by rw [hy0]; exact hactive
    have hypassive (i : Fin 7) (hi : i ≠ 0) : S.conjAct (y i) = 1 := by
      have hc : S.conjAct (S.inl (c i hi)) = 1 :=
        MonoidHom.mem_ker.mp (S.ker_rightHom_le_ker_conjAct
          (MonoidHom.mem_ker.mpr (S.rightHom_inl (c i hi))))
      simp only [y, dite_eq_right hi, map_mul, hc, hpassive i hi, one_mul]
    have hysq (i : Fin 7) (hi : i ≠ 0) : ∃ a : N, y i ^ 2 = S.inl a ∧ inversionMixedParity a = parity i := by
      obtain ⟨a, hia, hpa⟩ := hsq i hi
      refine ⟨c i hi ^ 2 * a, ?_, (square_translate_inversion_parity _ _).trans hpa⟩
      simpa only [y, dite_eq_right hi] using
        rankSevenInversionSquareAfterTranslate S (x i) (hpassive i hi) (c i hi) a hia
    refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y ?_ hbij, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0
      · subst i; rw [hy0]
      · simp [y, hi, S.rightHom_inl]
    · intro i
      by_cases hi : i = 0
      · subst i
        simpa only [action, ite_eq_left rfl] using hyactive
      · simpa only [action, ite_eq_right hi] using hypassive i hi
    · intro i
      by_cases hi : i = 0
      · subst i
        have hk : y 0 ^ 2 ∈ S.rightHom.ker := by
          change S.rightHom (y 0 ^ 2) = 1
          rw [map_pow, rankSevenBinaryQuotient_square]
        obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
        have ha' := fixed_square_of_active_lift S (y 0) a ha.symm
        rw [hyactive] at ha'
        change a⁻¹ = a at ha'
        exact ⟨⟨a, by simpa [A, Fixed] using ha'⟩, ha.symm⟩
      · obtain ⟨a, ha, hp⟩ := hysq i hi
        exact ⟨⟨a, by simpa [A, hi] using hp⟩, ha⟩
    · intro p
      have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · have hBswap : y p.val.2 * y 0 = S.inl (b p.val.2 hj) * (y 0 * y p.val.2) := by
          simpa only [y, dite_eq_right hj, hy0] using (hb p.val.2 hj).1
        obtain ⟨a, ha, hpa⟩ := hysq p.val.2 hj
        have hpair := activePairRelation_of_lifts S (y 0) (y p.val.2) α hyactive
          (hypassive p.val.2 hj) a (b p.val.2 hj) ha hBswap
        have hrel : a⁻¹ * a⁻¹ * (b p.val.2 hj) ^ 2 = 1 := hpair
        have hp := (inversion_pair_has_equal_parity _ _ hrel).symm.trans hpa
        exact ⟨⟨b p.val.2 hj, by simp [B, hi, hp, (hb p.val.2 hj).2]⟩, by simpa only [hi] using hBswap⟩
      · obtain ⟨b', hb'⟩ := swaps (y p.val.1) (y p.val.2)
        have hfix := fixed_swap_of_passive_lifts S (y 0) (y p.val.1) (y p.val.2)
          (hypassive p.val.1 hi) (hypassive p.val.2 hj) b' hb'
        rw [hyactive] at hfix
        change b'⁻¹ = b' at hfix
        exact ⟨⟨b', by simpa [B, hi, Fixed] using hfix⟩, hb'⟩)
  have hA (i : Fin 7) : Nat.card (A i) ≤ 4 := by
    by_cases hi : i = 0
    · simp only [A, ite_eq_left hi]
      change Nat.card {a : InversionMixedKernelEight // a⁻¹ = a} ≤ 4
      rw [card_inversion_fixed]
    · simp only [A, ite_eq_right hi]
      change Nat.card {a : InversionMixedKernelEight // inversionMixedParity a = parity i} ≤ 4
      rw [card_parity_fibre]
  have hB (p : ElementarySwapPosition (Fin 7)) :
      Nat.card (B p) ≤ if p.val.1 = 0 then 2 else 4 := by
    by_cases hp : p.val.1 = 0
    · simp only [B, ite_eq_left hp]
      change Nat.card {a : InversionMixedKernelEight //
        inversionMixedParity a = parity p.val.2 ∧ smallInversionSwap a} ≤ 2
      rw [card_small_inversion_swap_fibre]
    · simp only [B, ite_eq_right hp]
      change Nat.card {a : InversionMixedKernelEight // a⁻¹ = a} ≤ 4
      rw [card_inversion_fixed]
  exact hchart.trans ((Nat.mul_le_mul (prod_le_prod fun i _ => hA i)
    (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

/-- Re-mark the quotient to keep binary lifts standardized after a permutation. -/
private theorem exists_remark_rankSevenBinaryQuotient_perm {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E RankSevenBinaryQuotient) (x : Fin 7 → E)
    (hx : ∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1))
    (σ : Equiv.Perm (Fin 7)) :
    ∃ T : GroupExtension N E RankSevenBinaryQuotient,
      T.inl = S.inl ∧ T.conjAct = S.conjAct ∧
      ∀ i, T.rightHom (x (σ i)) = Multiplicative.ofAdd (Pi.single i 1) := by
  let L := LinearEquiv.piCongrLeft' (ZMod 2) (fun _ : Fin 7 => ZMod 2) σ.symm
  let e : RankSevenBinaryQuotient ≃* RankSevenBinaryQuotient := L.toAddEquiv.toMultiplicative
  refine ⟨remarkExtensionQuotient S e, rfl, remarkExtensionQuotient_conjAct S e, ?_⟩
  intro i
  change e (S.rightHom (x (σ i))) = _
  rw [hx]
  apply Multiplicative.ofAdd.injective.eq_iff.mpr
  funext j
  change (Pi.single (σ i) (1 : ZMod 2) : Fin 7 → ZMod 2) (σ j) =
    (Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) j
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (fun h' => h (σ.injective h')), Pi.single_eq_of_ne h]

private theorem rankSevenPassiveProductSquareParity {E : Type*} [Group E]
    (S : GroupExtension N₈ E Q₇) (x u v : E)
    (hx : S.conjAct x = MulEquiv.inv N₈) (hu : S.conjAct u = 1) (hv : S.conjAct v = 1)
    (a c : N₈) (ha : u ^ 2 = S.inl a) (hc : v ^ 2 = S.inl c) :
    ∃ d : N₈, (u * v) ^ 2 = S.inl d ∧
      inversionMixedParity d = inversionMixedParity a + inversionMixedParity c := by
  have hk : v * u * (u * v)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (v * u * (u * v)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom v) (S.rightHom u), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  have hb' : v * u = S.inl b * (u * v) := by rw [hb, inv_mul_cancel_right]
  have hfix := fixed_swap_of_passive_lifts S x u v hu hv b hb'
  rw [hx] at hfix
  change b⁻¹ = b at hfix
  refine ⟨b * (a * c), ?_, inversion_parity_of_fixed_mul b a c hfix⟩
  calc
    (u * v) ^ 2 = u * (v * u) * v := by simp only [pow_two, mul_assoc]
    _ = u * (S.inl b * (u * v)) * v := by rw [hb']
    _ = (u * S.inl b) * (u * v) * v := by simp only [mul_assoc]
    _ = (S.inl b * u) * (u * v) * v := by rw [(commute_inl_of_trivial_lift S u hu b).eq]
    _ = S.inl b * (u ^ 2 * v ^ 2) := by simp only [pow_two, mul_assoc]
    _ = S.inl (b * (a * c)) := by rw [ha, hc, map_mul, map_mul]

private theorem rankSevenInversionSquareExists {E : Type*} [Group E]
    (S : GroupExtension N₈ E Q₇) (u : E) : ∃ a : N₈, u ^ 2 = S.inl a := by
  have h : u ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (u ^ 2) = 1
    rw [map_pow, rankSevenBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ h)
  exact ⟨a, ha.symm⟩

private theorem exists_remark_rank_seven_inversion_parity_at_most_one {E : Type*} [Group E]
    (S : GroupExtension N₈ E Q₇) (x : Fin 7 → E)
    (hx : ∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1))
    (hactive : S.conjAct (x 0) = MulEquiv.inv N₈)
    (hpassive : ∀ i ≠ 0, S.conjAct (x i) = 1) :
    ∃ (pivot : Option (Fin 7)) (T : GroupExtension N₈ E Q₇) (y : Fin 7 → E),
      (∀ j, pivot = some j → j ≠ 0) ∧
      (∀ i, T.rightHom (y i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      T.conjAct (y 0) = MulEquiv.inv N₈ ∧ (∀ i ≠ 0, T.conjAct (y i) = 1) ∧
      ∀ i ≠ 0, ∃ a : N₈, y i ^ 2 = T.inl a ∧
        inversionMixedParity a = pivot.elim 0 (fun j => Pi.single j (1 : ZMod 2)) i := by
  classical
  choose a ha using fun i => rankSevenInversionSquareExists S (x i)
  by_cases hp : ∃ j : Fin 7, j ≠ 0 ∧ inversionMixedParity (a j) ≠ 0
  · obtain ⟨j, hj, hp⟩ := hp
    have hjp := zmod_two_eq_one_of_ne_zero _ hp
    let coeff (i : Fin 7) : ZMod 2 :=
      if i = 0 ∨ i = j then 0 else inversionMixedParity (a i)
    have hc0 : coeff 0 = 0 := ite_eq_left (Or.inl rfl)
    have hcj : coeff j = 0 := ite_eq_left (Or.inr rfl)
    let b := Pi.basisFun (ZMod 2) (Fin 7)
    let f : (Fin 7 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) coeff
    have hf (i : Fin 7) : f (Pi.single i 1) = coeff i := by
      simpa only [b, Pi.basisFun_apply] using b.constr_basis (ZMod 2) coeff i
    let w := LinearEquiv.transvection ((hf j).trans hcj)
    let T := remarkExtensionQuotient S w.toAddEquiv.toMultiplicative.symm
    let y (i : Fin 7) := if coeff i = 0 then x i else x i * x j
    have hy (i : Fin 7) :
        S.rightHom (y i) = w.toAddEquiv.toMultiplicative (Multiplicative.ofAdd (Pi.single i 1)) := by
      change S.rightHom (y i) = Multiplicative.ofAdd (w (Pi.single i 1))
      rw [LinearEquiv.transvection.apply, hf]
      by_cases hi : coeff i = 0
      · simpa [y, hi] using hx i
      · simp only [y, ite_eq_right hi, zmod_two_eq_one_of_ne_zero _ hi, one_smul, map_mul, hx i, hx j]
        rfl
    refine ⟨some j, T, y, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact Option.some.inj hi ▸ hj
    · intro i
      change w.toAddEquiv.toMultiplicative.symm (S.rightHom (y i)) = _
      rw [hy, MulEquiv.symm_apply_apply]
    · rw [remarkExtensionQuotient_conjAct]
      simpa [y, hc0] using hactive
    · intro i hi
      rw [remarkExtensionQuotient_conjAct]
      by_cases hc : coeff i = 0
      · simpa [y, hc] using hpassive i hi
      · simp [y, hc, hpassive i hi, hpassive j hj]
    · intro i hi
      change ∃ d : N₈, y i ^ 2 = S.inl d ∧ inversionMixedParity d = (Pi.single j (1 : ZMod 2) : Fin 7 → ZMod 2) i
      by_cases hij : i = j
      · subst i
        exact ⟨a j, by simpa [y, hcj] using ha j, by simpa using hjp⟩
      · have hc : coeff i = inversionMixedParity (a i) := by simp [coeff, hi, hij]
        rw [Pi.single_eq_of_ne hij]
        by_cases hzero : coeff i = 0
        · exact ⟨a i, by simpa [y, hzero] using ha i, hc.symm.trans hzero⟩
        · obtain ⟨d, hd, hdp⟩ := rankSevenPassiveProductSquareParity S (x 0) (x i) (x j)
            hactive (hpassive i hi) (hpassive j hj) (a i) (a j) (ha i) (ha j)
          exact ⟨d, by simpa [y, hzero] using hd, by
            rw [hdp, ← hc, zmod_two_eq_one_of_ne_zero _ hzero, hjp]
            decide +kernel⟩
  · refine ⟨none, S, x, by simp, hx, hactive, hpassive, ?_⟩
    intro i hi
    exact ⟨a i, ha i, by simpa using (not_ne_iff.mp (fun hp' => hp ⟨i, hi, hp'⟩))⟩

/-- A mixed abelian rank-seven chart with standard binary lifts, one acting by inversion. -/
def RankSevenMixedStandardInversionChart (E : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₈ E Q₇) (x : Fin 7 → E),
    (∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
    S.conjAct (x 0) = MulEquiv.inv N₈ ∧ ∀ i ≠ 0, S.conjAct (x i) = 1

private def rankSevenMixedPassiveParity (b : Bool) : Fin 7 → ZMod 2 :=
  if b then Pi.single 1 1 else 0

private def RankSevenPrescribedMixedInversionChart (b : Bool) (E : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₈ E Q₇) (x : Fin 7 → E),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = MulEquiv.inv N₈ ∧
    (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
    ∀ i ≠ 0, ∃ a : N₈, x i ^ 2 = S.inl a ∧ inversionMixedParity a = rankSevenMixedPassiveParity b i

private theorem rankSevenMixedStandardInversionChart_covered (E : FiniteGrp.{0})
    (hE : RankSevenMixedStandardInversionChart E) : ∃ b, RankSevenPrescribedMixedInversionChart b E := by
  classical
  obtain ⟨S, x, hx, ha, hp⟩ := hE
  obtain ⟨pivot, T, y, hpivot, hy, hya, hyp, hpar⟩ :=
    exists_remark_rank_seven_inversion_parity_at_most_one S x hx ha hp
  cases pivot with
  | none =>
    exact ⟨false, T, y, elementaryExtensionWord_bijective_of_binary_lifts T y hy, hya, hyp,
      hpar⟩
  | some j =>
    have hj : j ≠ 0 := hpivot j rfl
    let σ := Equiv.swap (1 : Fin 7) j
    have hσ₀ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm
    have hσ₁ : σ 1 = j := Equiv.swap_apply_left _ _
    obtain ⟨U, hUinl, hUconj, hU⟩ := exists_remark_rankSevenBinaryQuotient_perm T y hy σ
    refine ⟨true, U, y ∘ σ, elementaryExtensionWord_bijective_of_binary_lifts U (y ∘ σ) hU,
      ?_, ?_, ?_⟩
    · simpa only [Function.comp_apply, hUconj, hσ₀] using hya
    · intro i hi
      have hi' : σ i ≠ 0 := by rw [← hσ₀]; exact σ.injective.ne hi
      simpa only [Function.comp_apply, hUconj] using hyp (σ i) hi'
    · intro i hi
      have hi' : σ i ≠ 0 := by rw [← hσ₀]; exact σ.injective.ne hi
      obtain ⟨a, hsq, hpa⟩ := hpar (σ i) hi'
      refine ⟨a, by simpa only [Function.comp_apply, hUinl] using hsq, ?_⟩
      change inversionMixedParity a = (Pi.single 1 (1 : ZMod 2) : Fin 7 → ZMod 2) i
      change inversionMixedParity a = (Pi.single j (1 : ZMod 2) : Fin 7 → ZMod 2) (σ i) at hpa
      by_cases hh : i = 1
      · subst i
        simpa only [hσ₁, Pi.single_eq_same] using hpa
      · have hh' : σ i ≠ j := by rw [← hσ₁]; exact σ.injective.ne hh
        simpa only [Pi.single_eq_of_ne hh, Pi.single_eq_of_ne hh'] using hpa

/-- A standard inversion chart has two possible normalized patterns of passive
square parities, so the total class count is at most `2 ^ 51`. -/
theorem gWith_rank_seven_mixed_standard_inversion_le (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E → RankSevenMixedStandardInversionChart E) :
    gWith P n ≤ 2 ^ 51 := by
  classical
  have hc := Higman.gWith_le_sum_of_order_cover RankSevenPrescribedMixedInversionChart (P := P)
    (n := n) fun E hE hPE => rankSevenMixedStandardInversionChart_covered E (hP E hE hPE)
  calc
    _ ≤ ∑ b : Bool, gWith (RankSevenPrescribedMixedInversionChart b) n := hc
    _ ≤ ∑ _ : Bool, 2 ^ 50 := Finset.sum_le_sum fun b _ =>
      rankSevenMixedInversionPrescribed_le (RankSevenPrescribedMixedInversionChart b)
        n (rankSevenMixedPassiveParity b) (fun _ _ h => h)
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_seven_mixed_standard_inversion_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_seven_mixed_standard_inversion_le
