module

public import Erdos1160.BinarySquareZeroCount
public import Erdos1160.HigmanGaussianExact

/-!
# The rank count for involutions in binary dimension four
-/

@[expose] public section

namespace Erdos1160

open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private abbrev SquareZeroRank (r : ℕ) :=
  {f : V →ₗ[ZMod 2] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r}

private theorem card_squareZeroRank_le
    (hd : Module.finrank (ZMod 2) V = 4) (r : ℕ) (hr : r ≤ 2) :
    Nat.card (SquareZeroRank (V := V) r) ≤
      Higman.gaussCard 4 (4 - r) * ∏ i : Fin r, (2 ^ (4 - r) - 2 ^ i.val) := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (V →ₗ[ZMod 2] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun K : Submodule (ZMod 2) V => (K : Set V)) SetLike.coe_injective
  let A := SquareZeroRank (V := V) r
  let C := {K : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ K) = r}
  let : Fintype C := Fintype.ofFinite _
  let ker (f : A) : C :=
    ⟨f.val.ker, f.val.quotKerEquivRange.finrank_eq.trans f.property.2⟩
  let F (K : C) := {f : A // ker f = K}
  let T (K : C) := {t : Fin r → K.val // LinearIndependent (ZMod 2) t}
  have hC : Nat.card C = Higman.gaussCard 4 (4 - r) := by
    calc
      _ = Nat.card (Higman.DimSubspace V (4 - r)) := by
        apply Nat.card_congr (Equiv.subtypeEquivRight fun K => ?_)
        have h := K.finrank_quotient_add_finrank
        rw [hd] at h
        omega
      _ = _ := by rw [Higman.card_dimSubspace_eq_gaussCard, hd]
  have hfiber (K : C) :
      Nat.card (F K) ≤ ∏ i : Fin r, (2 ^ (4 - r) - 2 ^ i.val) := by
    let b := Module.finBasisOfFinrankEq (ZMod 2) (V ⧸ K.val) K.property
    let hker (f : F K) : f.val.val.ker = K.val := congrArg Subtype.val f.property
    let sub (f : F K) : f.val.val.range ≤ K.val :=
      (LinearMap.range_le_ker_iff.mpr f.val.property.1).trans (le_of_eq (hker f))
    let q (f : F K) := Submodule.quotEquivOfEq K.val f.val.val.ker (hker f).symm
    let L (f : F K) : (V ⧸ K.val) →ₗ[ZMod 2] K.val :=
      (Submodule.inclusion (sub f)).comp
        (f.val.val.quotKerEquivRange.toLinearMap.comp (q f).toLinearMap)
    have hL (f : F K) : Function.Injective (L f) :=
      (Submodule.inclusion_injective (sub f)).comp
        (f.val.val.quotKerEquivRange.injective.comp (q f).injective)
    have hEval (f : F K) (x : V) : ((L f (K.val.mkQ x)).val : V) = f.val.val x := by
      simp only [L, q, LinearMap.comp_apply, Submodule.coe_inclusion, Submodule.mkQ_apply,
        LinearEquiv.coe_toLinearMap, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]
    let code (f : F K) : T K :=
      ⟨fun i => L f (b i), b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (hL f))⟩
    have hcode : Function.Injective code := by
      intro f g h
      have hmaps : L f = L g :=
        b.ext fun i => congrArg (fun t : T K => t.val i) h
      apply Subtype.ext
      apply Subtype.ext
      ext x
      exact (hEval f x).symm.trans
        ((congrArg (fun a : (V ⧸ K.val) →ₗ[ZMod 2] K.val => (a (K.val.mkQ x)).val) hmaps).trans
          (hEval g x))
    have hdim : Module.finrank (ZMod 2) K.val = 4 - r := by
      have h := K.val.finrank_quotient_add_finrank
      rw [K.property, hd] at h
      omega
    calc
      Nat.card (F K) ≤ Nat.card (T K) := Nat.card_le_card_of_injective code hcode
      _ = _ := by
        have hle : r ≤ Module.finrank (ZMod 2) K.val := by omega
        change Nat.card {t : Fin r → K.val // LinearIndependent (ZMod 2) t} = _
        rw [card_linearIndependent hle, hdim, ZMod.card]
  calc
    Nat.card A = Nat.card (Σ K : C, F K) := Nat.card_congr (Equiv.sigmaFiberEquiv ker).symm
    _ = ∑ K : C, Nat.card (F K) := Nat.card_sigma
    _ ≤ ∑ _ : C, ∏ i : Fin r, (2 ^ (4 - r) - 2 ^ i.val) :=
      Finset.sum_le_sum fun K _ => hfiber K
    _ = _ := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, hC]

omit [Finite V] in
private theorem squareZero_of_involutiveLinearEquiv (e : V ≃ₗ[ZMod 2] V) (he : e ^ 2 = 1) :
    let f := e.toLinearMap + LinearMap.id
    f.comp f = 0 := by
  dsimp only
  ext x
  change e (e x + x) + (e x + x) = 0
  have he' : e (e x) = x :=
    congrArg (fun a : V ≃ₗ[ZMod 2] V => a x) (by simpa only [pow_two] using he)
  have hadd (y : V) : y + y = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  rw [map_add, he']
  calc
    (x + e x) + (e x + x) = (x + x) + (e x + e x) := by ac_rfl
    _ = 0 := by rw [hadd, hadd, zero_add]

/-- The 316 bound sums the three square-zero ranks. A kernel of codimension
one leaves a choice of a nonzero vector. A kernel of codimension two leaves
a choice of an ordered basis. -/
theorem card_binary_involutions_finrank_four_le_316
    (hd : Module.finrank (ZMod 2) V = 4) :
    Nat.card {e : V ≃ₗ[ZMod 2] V // e ^ 2 = 1} ≤ 316 := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (V →ₗ[ZMod 2] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let I := {e : V ≃ₗ[ZMod 2] V // e ^ 2 = 1}
  let f (e : I) := e.val.toLinearMap + LinearMap.id
  have hz (e : I) : (f e).comp (f e) = 0 := squareZero_of_involutiveLinearEquiv _ e.property
  have hr (e : I) : Module.finrank (ZMod 2) (f e).range ≤ 2 := by
    have hle := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (hz e))
    have hsum := (f e).finrank_range_add_finrank_ker
    rw [hd] at hsum
    omega
  let B (r : Fin 3) := SquareZeroRank (V := V) r.val
  let code (e : I) : Σ r : Fin 3, B r := ⟨⟨_, Nat.lt_succ_of_le (hr e)⟩, ⟨f e, hz e, rfl⟩⟩
  have hcode : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact add_right_cancel (congrArg (fun z : Σ r : Fin 3, B r => z.2.val x) h)
  have hfull : Higman.gaussCard 4 4 = 1 := by
    rw [Higman.gaussCard_eq_product_div (by decide : 4 ≤ 4)]
    decide +kernel
  calc
    Nat.card I ≤ Nat.card (Σ r : Fin 3, B r) := Nat.card_le_card_of_injective code hcode
    _ = ∑ r : Fin 3, Nat.card (B r) := Nat.card_sigma
    _ ≤ ∑ r : Fin 3, Higman.gaussCard 4 (4 - r.val) * ∏ i : Fin r.val, (2 ^ (4 - r.val) - 2 ^ i.val) :=
      Finset.sum_le_sum fun r _ => card_squareZeroRank_le hd r.val (by omega)
    _ = _ := by
      rw [Fin.sum_univ_three]
      change Higman.gaussCard 4 4 * _ + Higman.gaussCard 4 3 * _ + Higman.gaussCard 4 2 * _ = 316
      rw [hfull, Higman.gaussCard_three_eq (by decide), Higman.gaussCard_two_eq (by decide)]
      decide +kernel

end Erdos1160

/-- info: 'Erdos1160.card_binary_involutions_finrank_four_le_316' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_involutions_finrank_four_le_316
