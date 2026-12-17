module

public import Erdos1160.RankSixInversionParityCount
public import Erdos1160.ElementaryBinaryWordChart
public import Erdos1160.RankSevenFrattiniAction
import Erdos1160.RankSixBinaryRemark
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.LinearAlgebra.Transvection.Basic
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.SingleActiveExtension

/-!
# Normalizing the passive parities in a rank-six inversion chart

Replacing a passive lift by its product with another passive lift adds their
square parities. A change of binary quotient coordinates concentrates all
nonzero passive square parities in one basis position.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N₈" => InversionMixedKernelEight
local notation "Q₆" => RankSixBinaryQuotient

local instance : Fintype N₈ := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance : DecidableEq N₈ := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem inversion_parity_of_fixed_mul :
    ∀ b a c : N₈, b⁻¹ = b →
        inversionMixedParity (b * (a * c)) = inversionMixedParity a + inversionMixedParity c := by
  decide +kernel

private theorem zmod_two_eq_one_of_ne_zero : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by
  decide +kernel

private theorem passive_product_square_parity {E : Type*} [Group E]
    (S : GroupExtension N₈ E Q₆) (x u v : E)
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

private theorem square_lift_exists {E : Type*} [Group E]
    (S : GroupExtension N₈ E Q₆) (u : E) : ∃ a : N₈, u ^ 2 = S.inl a := by
  have h : u ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (u ^ 2) = 1
    rw [map_pow, rankSixBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ h)
  exact ⟨a, ha.symm⟩

private theorem exists_remark_rank_six_inversion_parity_at_most_one {E : Type*} [Group E]
    (S : GroupExtension N₈ E Q₆) (x : Fin 6 → E)
    (hx : ∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1))
    (hactive : S.conjAct (x 0) = MulEquiv.inv N₈)
    (hpassive : ∀ i ≠ 0, S.conjAct (x i) = 1) :
    ∃ (pivot : Option (Fin 6)) (T : GroupExtension N₈ E Q₆) (y : Fin 6 → E),
      (∀ j, pivot = some j → j ≠ 0) ∧
      (∀ i, T.rightHom (y i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
      T.conjAct (y 0) = MulEquiv.inv N₈ ∧ (∀ i ≠ 0, T.conjAct (y i) = 1) ∧
      ∀ i ≠ 0, ∃ a : N₈, y i ^ 2 = T.inl a ∧
        inversionMixedParity a = pivot.elim 0 (fun j => Pi.single j (1 : ZMod 2)) i := by
  classical
  choose a ha using fun i => square_lift_exists S (x i)
  by_cases hp : ∃ j : Fin 6, j ≠ 0 ∧ inversionMixedParity (a j) ≠ 0
  · obtain ⟨j, hj, hp⟩ := hp
    have hjp := zmod_two_eq_one_of_ne_zero _ hp
    let coeff (i : Fin 6) : ZMod 2 :=
      if i = 0 ∨ i = j then 0 else inversionMixedParity (a i)
    have hc0 : coeff 0 = 0 := ite_eq_left (Or.inl rfl)
    have hcj : coeff j = 0 := ite_eq_left (Or.inr rfl)
    let b := Pi.basisFun (ZMod 2) (Fin 6)
    let f : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) coeff
    have hf (i : Fin 6) : f (Pi.single i 1) = coeff i := by
      simpa only [b, Pi.basisFun_apply] using b.constr_basis (ZMod 2) coeff i
    let w := LinearEquiv.transvection ((hf j).trans hcj)
    let T := remarkExtensionQuotient S w.toAddEquiv.toMultiplicative.symm
    let y (i : Fin 6) := if coeff i = 0 then x i else x i * x j
    have hy (i : Fin 6) :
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
      change ∃ d : N₈, y i ^ 2 = S.inl d ∧ inversionMixedParity d = (Pi.single j (1 : ZMod 2) : Fin 6 → ZMod 2) i
      by_cases hij : i = j
      · subst i
        exact ⟨a j, by simpa [y, hcj] using ha j, by simpa using hjp⟩
      · have hc : coeff i = inversionMixedParity (a i) := by simp [coeff, hi, hij]
        rw [Pi.single_eq_of_ne hij]
        by_cases hzero : coeff i = 0
        · exact ⟨a i, by simpa [y, hzero] using ha i, hc.symm.trans hzero⟩
        · obtain ⟨d, hd, hdp⟩ := passive_product_square_parity S (x 0) (x i) (x j)
            hactive (hpassive i hi) (hpassive j hj) (a i) (a j) (ha i) (ha j)
          exact ⟨d, by simpa [y, hzero] using hd, by
            rw [hdp, ← hc, zmod_two_eq_one_of_ne_zero _ hzero, hjp]
            decide +kernel⟩
  · refine ⟨none, S, x, by simp, hx, hactive, hpassive, ?_⟩
    intro i hi
    exact ⟨a i, ha i, by simpa using (not_ne_iff.mp (fun hp' => hp ⟨i, hi, hp'⟩))⟩

/-- A mixed abelian rank-six chart with standard binary lifts, one acting by inversion. -/
def RankSixStandardInversionChart (E : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₈ E Q₆) (x : Fin 6 → E),
    (∀ i, S.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
    S.conjAct (x 0) = MulEquiv.inv N₈ ∧ ∀ i ≠ 0, S.conjAct (x i) = 1

private def normalizedPassiveParity (b : Bool) : Fin 6 → ZMod 2 :=
  if b then Pi.single 1 1 else 0

private def PrescribedPassiveInversionChart (b : Bool) (E : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₈ E Q₆) (x : Fin 6 → E),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = MulEquiv.inv N₈ ∧
    (∀ i ≠ 0, S.conjAct (x i) = 1) ∧
    ∀ i ≠ 0, ∃ a : N₈, x i ^ 2 = S.inl a ∧ inversionMixedParity a = normalizedPassiveParity b i

private theorem rankSixStandardInversionChart_covered (E : FiniteGrp.{0})
    (hE : RankSixStandardInversionChart E) : ∃ b, PrescribedPassiveInversionChart b E := by
  classical
  obtain ⟨S, x, hx, ha, hp⟩ := hE
  obtain ⟨pivot, T, y, hpivot, hy, hya, hyp, hpar⟩ :=
    exists_remark_rank_six_inversion_parity_at_most_one S x hx ha hp
  cases pivot with
  | none =>
    exact ⟨false, T, y, elementaryExtensionWord_bijective_of_binary_lifts T y hy, hya, hyp,
      hpar⟩
  | some j =>
    have hj : j ≠ 0 := hpivot j rfl
    let σ := Equiv.swap (1 : Fin 6) j
    have hσ₀ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm
    have hσ₁ : σ 1 = j := Equiv.swap_apply_left _ _
    obtain ⟨U, hUinl, hUconj, hU⟩ := exists_remark_rankSixBinaryQuotient_perm T y hy σ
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
      change inversionMixedParity a = (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) i
      change inversionMixedParity a = (Pi.single j (1 : ZMod 2) : Fin 6 → ZMod 2) (σ i) at hpa
      by_cases hh : i = 1
      · subst i
        simpa only [hσ₁, Pi.single_eq_same] using hpa
      · have hh' : σ i ≠ j := by rw [← hσ₁]; exact σ.injective.ne hh
        simpa only [Pi.single_eq_of_ne hh, Pi.single_eq_of_ne hh'] using hpa

/-- A standard inversion chart has two possible normalized patterns of passive
square parities, so the total class count is at most thirty-eight bits. -/
theorem gWith_rank_six_standard_inversion_le (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E → RankSixStandardInversionChart E) :
    gWith P n ≤ 2 ^ 38 := by
  classical
  have hc := Higman.gWith_le_sum_of_order_cover PrescribedPassiveInversionChart (P := P)
    (n := n) fun E hE hPE => rankSixStandardInversionChart_covered E (hP E hE hPE)
  calc
    _ ≤ ∑ b : Bool, gWith (PrescribedPassiveInversionChart b) n := hc
    _ ≤ ∑ _ : Bool, 2 ^ 37 := Finset.sum_le_sum fun b _ =>
      gWith_single_inversion_six_lifts_of_passive_parities_le (PrescribedPassiveInversionChart b)
        n (normalizedPassiveParity b) (fun _ _ h => h)
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_six_standard_inversion_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_six_standard_inversion_le
