module

public import Erdos1160.BinaryAlternatingBasis

import Erdos1160.ExponentTwoLayerBranching
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Order.Sym2

/-!
# Counting alternating forms over the binary field by rank

An alternating form is determined by its radical and the strict off-diagonal
entries of the form on the quotient by that radical.
-/

@[expose] public section

set_option autoImplicit false

open LinearMap (BilinForm)
open scoped BigOperators

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private def quotientBinaryAlternating (B : BilinForm (ZMod 2) V) (hB : B.IsAlt)
    (K : Submodule (ZMod 2) V) (hK : K ≤ B.ker) : BilinForm (ZMod 2) (V ⧸ K) :=
  LinearMap.IsRefl.liftQ₂ B K hB.isRefl hK

private theorem quotientBinaryAlternating_apply_mkQ (B : BilinForm (ZMod 2) V)
    (hB : B.IsAlt) (K : Submodule (ZMod 2) V) (hK : K ≤ B.ker) (x y : V) :
    quotientBinaryAlternating B hB K hK (K.mkQ x) (K.mkQ y) = B x y := by
  rw [quotientBinaryAlternating, Submodule.mkQ_apply, Submodule.mkQ_apply, LinearMap.liftQ₂_mk]

private theorem quotientBinaryAlternating_isAlt (B : BilinForm (ZMod 2) V)
    (hB : B.IsAlt) (K : Submodule (ZMod 2) V) (hK : K ≤ B.ker) :
    (quotientBinaryAlternating B hB K hK).IsAlt := by
  intro x
  obtain ⟨y, rfl⟩ := K.mkQ_surjective x
  rw [quotientBinaryAlternating_apply_mkQ]
  exact hB.self_eq_zero y

private theorem finite_binaryBilinForm [Finite V] : Finite (BilinForm (ZMod 2) V) := by
  let : Finite (V →ₗ[ZMod 2] ZMod 2) := Finite.of_injective
    (fun f : V →ₗ[ZMod 2] ZMod 2 => (f : V → ZMod 2)) DFunLike.coe_injective
  exact Finite.of_injective
    (fun B : BilinForm (ZMod 2) V => (B : V → V →ₗ[ZMod 2] ZMod 2))
    DFunLike.coe_injective

/-- A rank fiber is counted by its radical and the alternating form
on its quotient. -/
theorem card_binaryAlternating_rank_le_gaussian [Finite V] (r : ℕ) :
    Nat.card {B : BilinForm (ZMod 2) V //
      B.IsAlt ∧ Module.finrank (ZMod 2) B.range = r} ≤
      4 * 2 ^ (r * (Module.finrank (ZMod 2) V - r) + r.choose 2) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (BilinForm (ZMod 2) V) := finite_binaryBilinForm
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun K : Submodule (ZMod 2) V => (K : Set V)) SetLike.coe_injective
  let X := {B : BilinForm (ZMod 2) V // B.IsAlt ∧ Module.finrank (ZMod 2) B.range = r}
  let C := {K : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ K) = r}
  let radical (B : X) : C := ⟨B.val.ker, B.val.quotKerEquivRange.finrank_eq.trans B.property.2⟩
  let Fiber (K : C) := {B : X // radical B = K}
  let P := {p : Sym2 (Fin r) // ¬ p.IsDiag}
  let : Fintype C := Fintype.ofFinite C
  let : ∀ K : C, Finite (Fiber K) := fun _ => inferInstance
  have hfiber (K : C) : Nat.card (Fiber K) ≤ 2 ^ r.choose 2 := by
    let b := Module.finBasisOfFinrankEq (ZMod 2) (V ⧸ K.val) K.property
    have hK (F : Fiber K) : K.val ≤ F.val.val.ker :=
      (congrArg (fun S : C => S.val) F.property).ge
    let Q (F : Fiber K) := quotientBinaryAlternating F.val.val F.val.property.1 K.val (hK F)
    have hAlt (F : Fiber K) : (Q F).IsAlt :=
      quotientBinaryAlternating_isAlt F.val.val F.val.property.1 K.val (hK F)
    let code (F : Fiber K) (p : P) : ZMod 2 :=
      let ij := Sym2.sortEquiv p.val
      Q F (b ij.val.1) (b ij.val.2)
    have hinj : Function.Injective code := by
      intro F G h
      have hlt {i j : Fin r} (hij : i < j) : Q F (b i) (b j) = Q G (b i) (b j) := by
        let p : P := ⟨Sym2.mk i j, fun hdiag => hij.ne (Sym2.mk_isDiag_iff.mp hdiag)⟩
        have hp : Sym2.sortEquiv p.val =
            (⟨(i, j), hij.le⟩ : {q : Fin r × Fin r // q.1 ≤ q.2}) :=
          Sym2.sortEquiv.apply_symm_apply ⟨(i, j), hij.le⟩
        simpa only [code, hp] using congrFun h p
      have hQ : Q F = Q G := by
        apply BilinForm.ext_basis b
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hlt hij
        · rw [(hAlt F).self_eq_zero, (hAlt G).self_eq_zero]
        · rw [← (hAlt F).neg_eq (b j) (b i), ← (hAlt G).neg_eq (b j) (b i), hlt hji]
      apply Subtype.ext
      apply Subtype.ext
      apply BilinForm.ext
      intro x y
      simpa only [Q, quotientBinaryAlternating_apply_mkQ] using
        congrArg (fun D : BilinForm (ZMod 2) (V ⧸ K.val) => D (K.val.mkQ x) (K.val.mkQ y)) hQ
    calc
      _ ≤ Nat.card (P → ZMod 2) := Nat.card_le_card_of_injective code hinj
      _ = _ := by
        rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
        simp only [P, Sym2.card_subtype_not_diag, Fintype.card_fin]
  calc
    Nat.card X = Nat.card (Σ K : C, Fiber K) := Nat.card_congr (Equiv.sigmaFiberEquiv radical).symm
    _ = ∑ K : C, Nat.card (Fiber K) := Nat.card_sigma
    _ ≤ ∑ _K : C, 2 ^ r.choose 2 := Finset.sum_le_sum fun K _ => hfiber K
    _ = Nat.card C * 2 ^ r.choose 2 := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    _ ≤ (4 * 2 ^ (r * (Module.finrank (ZMod 2) V - r))) * 2 ^ r.choose 2 :=
      Nat.mul_le_mul_right _ (card_binaryCodimension_le_four_mul_pow (V := V) r)
    _ = _ := by rw [Nat.mul_assoc, ← pow_add]

private theorem even_finrank_binaryAlternating_range [Finite V]
    (B : BilinForm (ZMod 2) V) (hB : B.IsAlt) :
    ∃ a : ℕ, Module.finrank (ZMod 2) B.range = 2 * a := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let Q := quotientBinaryAlternating B hB B.ker le_rfl
  have hker : Q.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨x, rfl⟩ := B.ker.mkQ_surjective q
    have hx : x ∈ B.ker := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro y
      simpa only [Q, quotientBinaryAlternating_apply_mkQ, LinearMap.zero_apply] using
        DFunLike.congr_fun (LinearMap.mem_ker.mp hq) (B.ker.mkQ y)
    apply (Submodule.mem_bot (ZMod 2)).mpr
    exact (Submodule.Quotient.mk_eq_zero B.ker).mpr hx
  let d := Module.finrank (ZMod 2) (V ⧸ B.ker)
  obtain ⟨a, ha, b, hb⟩ :=
    exists_binaryAlternatingBasis d rfl Q (quotientBinaryAlternating_isAlt B hB B.ker le_rfl)
  have hd : d = 2 * a := by
    by_contra hne
    let i : Fin d := ⟨2 * a, by omega⟩
    have hbi : Q (b i) = 0 := by
      apply b.ext
      intro j
      rw [hb, LinearMap.zero_apply, binaryAlternatingEntry]
      apply ite_eq_right
      have hi : i.val = 2 * a := rfl
      omega
    have hi : b i ∈ Q.ker := LinearMap.mem_ker.mpr hbi
    rw [hker] at hi
    exact b.ne_zero i ((Submodule.mem_bot (ZMod 2)).mp hi)
  exact ⟨a, B.quotKerEquivRange.finrank_eq.symm.trans hd⟩

/-- Alternating forms of rank exactly `2 * a` number at most
`4 * 2 ^ (a * (2 * d - 2 * a - 1))`. -/
theorem card_binaryAlternating_rank_two_mul_le [Finite V] (a : ℕ)
    (ha : 2 * a ≤ Module.finrank (ZMod 2) V) :
    Nat.card {B : BilinForm (ZMod 2) V //
      B.IsAlt ∧ Module.finrank (ZMod 2) B.range = 2 * a} ≤
      4 * 2 ^ (a * (2 * Module.finrank (ZMod 2) V - 2 * a - 1)) := by
  let d := Module.finrank (ZMod 2) V
  have hchoose : (2 * a).choose 2 = a * (2 * a - 1) := by
    rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide)]
  have hexp : 2 * a * (d - 2 * a) + (2 * a).choose 2 = a * (2 * d - 2 * a - 1) := by
    by_cases hz : a = 0
    · simp [hz]
    have h : 2 * (d - 2 * a) + (2 * a - 1) = 2 * d - 2 * a - 1 := by omega
    rw [hchoose, show 2 * a * (d - 2 * a) = a * (2 * (d - 2 * a)) by ac_rfl,
      ← Nat.mul_add, h]
  change _ ≤ 4 * 2 ^ (a * (2 * d - 2 * a - 1))
  rw [← hexp]
  exact card_binaryAlternating_rank_le_gaussian (V := V) (2 * a)

private theorem binaryAlternatingExponent_succ {d a : ℕ} (ha : 2 * (a + 1) ≤ d) :
    a * (2 * d - 2 * a - 1) + 1 ≤ (a + 1) * (2 * d - 2 * (a + 1) - 1) := by
  let c := 2 * d - 2 * (a + 1) - 1
  have hc : 2 * a + 1 ≤ c := by dsimp [c]; omega
  have h : 2 * d - 2 * a - 1 = c + 2 := by dsimp [c]; omega
  rw [h]
  change a * (c + 2) + 1 ≤ (a + 1) * c
  rw [Nat.mul_add, Nat.add_mul, one_mul]
  omega

private theorem sum_binaryAlternatingExponent_le (d A : ℕ) (hA : 2 * A ≤ d) :
    ∑ a ∈ Finset.range (A + 1), 2 ^ (a * (2 * d - 2 * a - 1)) ≤
      2 * 2 ^ (A * (2 * d - 2 * A - 1)) := by
  induction A with
  | zero => simp
  | succ a ih =>
    let e := (a + 1) * (2 * d - 2 * (a + 1) - 1)
    have hpow : 2 * 2 ^ (a * (2 * d - 2 * a - 1)) ≤ 2 ^ e := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (binaryAlternatingExponent_succ hA)
    rw [Finset.sum_range_succ]
    calc
      _ ≤ 2 ^ e + 2 ^ e := Nat.add_le_add_right ((ih (by omega)).trans hpow) _
      _ = _ := (two_mul _).symm

/-- Alternating forms of rank at most `2 * A` number at most
`2 ^ (A * (2 * d - 2 * A - 1) + 3)`. -/
theorem card_binaryAlternating_rank_atMost_two_mul_le [Finite V] (A : ℕ)
    (hA : 2 * A ≤ Module.finrank (ZMod 2) V) :
    Nat.card {B : BilinForm (ZMod 2) V //
      B.IsAlt ∧ Module.finrank (ZMod 2) B.range ≤ 2 * A} ≤
      2 ^ (A * (2 * Module.finrank (ZMod 2) V - 2 * A - 1) + 3) := by
  let : Finite (BilinForm (ZMod 2) V) := finite_binaryBilinForm
  let d := Module.finrank (ZMod 2) V
  let X := {B : BilinForm (ZMod 2) V // B.IsAlt ∧ Module.finrank (ZMod 2) B.range ≤ 2 * A}
  let F (a : Fin (A + 1)) := {B : BilinForm (ZMod 2) V //
    B.IsAlt ∧ Module.finrank (ZMod 2) B.range = 2 * a.val}
  let : ∀ a : Fin (A + 1), Finite (F a) := fun _ => inferInstance
  let code (B : X) : Σ a, F a :=
    ⟨⟨Module.finrank (ZMod 2) B.val.range / 2, by have h := B.property.2; omega⟩,
      ⟨B.val, B.property.1, by
        obtain ⟨a, ha⟩ := even_finrank_binaryAlternating_range B.val B.property.1
        change Module.finrank (ZMod 2) B.val.range = 2 * (Module.finrank (ZMod 2) B.val.range / 2)
        omega⟩⟩
  have hcode : Function.Injective code := by
    intro B B' h
    exact Subtype.ext (congrArg (fun c : Σ a, F a => c.2.val) h)
  calc
    Nat.card X ≤ Nat.card (Σ a, F a) := Nat.card_le_card_of_injective code hcode
    _ = ∑ a : Fin (A + 1), Nat.card (F a) := Nat.card_sigma
    _ ≤ ∑ a : Fin (A + 1), 4 * 2 ^ (a.val * (2 * d - 2 * a.val - 1)) :=
      Finset.sum_le_sum fun a _ => card_binaryAlternating_rank_two_mul_le (V := V) a.val (by
        have ha := a.isLt
        omega)
    _ = 4 * ∑ a ∈ Finset.range (A + 1), 2 ^ (a * (2 * d - 2 * a - 1)) := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a : ℕ => 4 * 2 ^ (a * (2 * d - 2 * a - 1)))]
    _ ≤ 4 * (2 * 2 ^ (A * (2 * d - 2 * A - 1))) :=
      Nat.mul_le_mul_left _ (sum_binaryAlternatingExponent_le d A hA)
    _ = _ := by
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_comm]
      rfl

end Erdos1160

/-- info: 'Erdos1160.card_binaryAlternating_rank_atMost_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binaryAlternating_rank_atMost_two_mul_le
