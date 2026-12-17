module

public import Erdos1160.FrattiniInvolutiveLiftCount
public import Erdos1160.HigmanClassTwoEffective
import all Erdos1160.BinarySquareZeroCount

/-!
# Counting binary involutions using their kernels

A square-zero endomorphism of rank `r` has a kernel of codimension `r`.
Its map from the quotient to the kernel is injective, so its values on a
quotient basis form an independent tuple in the kernel.
-/

@[expose] public section

namespace Erdos1160

open Higman

/-- Count the kernels and injective quotient maps for all square-zero ranks. -/
def binaryInvolutionSum (d : ℕ) : ℕ :=
  ∑ r : Fin (d / 2 + 1),
    gaussProduct d (d - r.val) * ∏ i : Fin r.val, (2 ^ (d - r.val) - 2 ^ i.val)

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private theorem card_binary_square_zero_rank_le_gauss (r : ℕ)
    (hr : 2 * r ≤ Module.finrank (ZMod 2) V) :
    Nat.card {f : V →ₗ[ZMod 2] V //
      f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r} ≤
        gaussProduct (Module.finrank (ZMod 2) V) (Module.finrank (ZMod 2) V - r) *
          ∏ i : Fin r, (2 ^ (Module.finrank (ZMod 2) V - r) - 2 ^ i.val) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let d := Module.finrank (ZMod 2) V
  let C := {W : Submodule (ZMod 2) V // Module.finrank (ZMod 2) (V ⧸ W) = r}
  let A := {f : V →ₗ[ZMod 2] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r}
  let B (W : C) := {g : (V ⧸ W.val) →ₗ[ZMod 2] W.val // Function.Injective g}
  let D := Σ W : C, B W
  let code (f : A) : D :=
    ⟨⟨f.val.ker, f.val.quotKerEquivRange.finrank_eq.trans f.property.2⟩,
      ⟨(Submodule.inclusion (LinearMap.range_le_ker_iff.mpr f.property.1)).comp
        f.val.quotKerEquivRange.toLinearMap,
        (Submodule.inclusion_injective (LinearMap.range_le_ker_iff.mpr f.property.1)).comp
          f.val.quotKerEquivRange.injective⟩⟩
  have hcode : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simpa only [code, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion,
      Submodule.mkQ_apply, LinearMap.quotKerEquivRange_apply_mk] using
      congrArg (fun a : D => ((a.2.val (a.1.val.mkQ x)).val : V)) h
  let : Finite (Submodule (ZMod 2) V) := Finite.of_injective
    (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
  let (W : C) : Finite (V ⧸ W.val) := Finite.of_surjective W.val.mkQ W.val.mkQ_surjective
  let (W : C) : Finite (B W) := by
    let : Finite ((V ⧸ W.val) →ₗ[ZMod 2] W.val) := Finite.of_injective DFunLike.coe
      DFunLike.coe_injective
    exact Subtype.finite
  let : Fintype C := Fintype.ofFinite _
  have hdim (W : C) : Module.finrank (ZMod 2) W.val = d - r := by
    have h := W.val.finrank_quotient_add_finrank
    rw [W.property] at h
    change r + Module.finrank (ZMod 2) W.val = d at h
    omega
  let e : C ≃ DimSubspace V (d - r) := Equiv.subtypeEquivRight fun W => by
    have h := W.finrank_quotient_add_finrank
    change Module.finrank (ZMod 2) (V ⧸ W) + Module.finrank (ZMod 2) W = d at h
    change Module.finrank (ZMod 2) (V ⧸ W) = r ↔ Module.finrank (ZMod 2) W = d - r
    change 2 * r ≤ d at hr
    omega
  have hcard (W : C) : Nat.card (B W) ≤ ∏ i : Fin r, (2 ^ (d - r) - 2 ^ i.val) := by
    let b := (Module.finBasis (ZMod 2) (V ⧸ W.val)).reindex (finCongr W.property)
    let T := {x : Fin r → W.val // LinearIndependent (ZMod 2) x}
    let values (g : B W) : T :=
      ⟨g.val ∘ b, b.linearIndependent.map' g.val (LinearMap.ker_eq_bot.mpr g.property)⟩
    have hinj : Function.Injective values := by
      intro g h heq
      apply Subtype.ext
      apply b.ext
      intro i
      exact congrArg (fun x : T => x.val i) heq
    have hrW : r ≤ Module.finrank (ZMod 2) W.val := by
      rw [hdim W]
      change 2 * r ≤ d at hr
      omega
    have hT := card_linearIndependent (K := ZMod 2) (V := W.val) hrW
    rw [hdim W, ZMod.card] at hT
    exact (Nat.card_le_card_of_injective values hinj).trans_eq hT
  calc
    Nat.card A ≤ Nat.card D := Nat.card_le_card_of_injective code hcode
    _ = ∑ W : C, Nat.card (B W) := Nat.card_sigma
    _ ≤ ∑ _ : C, ∏ i : Fin r, (2 ^ (d - r) - 2 ^ i.val) :=
      Finset.sum_le_sum fun W _ => hcard W
    _ = _ := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card,
        Nat.card_congr e, card_dimSubspace_eq_gaussCard, gaussProduct_eq_gaussCard]

private theorem card_binary_square_zero_le_involutionSum :
    Nat.card {f : V →ₗ[ZMod 2] V // f.comp f = 0} ≤
      binaryInvolutionSum (Module.finrank (ZMod 2) V) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Finite (V →ₗ[ZMod 2] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let d := Module.finrank (ZMod 2) V
  let A := {f : V →ₗ[ZMod 2] V // f.comp f = 0}
  let rank (f : A) := Module.finrank (ZMod 2) f.val.range
  let C (r : Fin (d / 2 + 1)) :=
    {f : V →ₗ[ZMod 2] V // f.comp f = 0 ∧ Module.finrank (ZMod 2) f.range = r.val}
  have hr (f : A) : rank f ≤ d / 2 := by
    have hle := Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr f.property)
    have hadd := f.val.finrank_range_add_finrank_ker
    change rank f ≤ Module.finrank (ZMod 2) f.val.ker at hle
    change rank f + Module.finrank (ZMod 2) f.val.ker = d at hadd
    omega
  let code (f : A) : Σ r, C r :=
    ⟨⟨rank f, Nat.lt_succ_of_le (hr f)⟩, ⟨f.val, f.property, rfl⟩⟩
  have hinj : Function.Injective code := by
    intro f g h
    exact Subtype.ext (congrArg (fun c : Σ r, C r => c.2.val) h)
  calc
    Nat.card A ≤ Nat.card (Σ r, C r) := Nat.card_le_card_of_injective code hinj
    _ = ∑ r, Nat.card (C r) := Nat.card_sigma
    _ ≤ binaryInvolutionSum d := Finset.sum_le_sum fun r _ =>
      card_binary_square_zero_rank_le_gauss r.val (by have := r.isLt; omega)

/-- The binary involutions inject into square-zero endomorphisms by adding the identity. -/
theorem card_binary_involutive_linear_equiv_le_involutionSum :
    Nat.card {e : V ≃ₗ[ZMod 2] V // Function.Involutive e} ≤
      binaryInvolutionSum (Module.finrank (ZMod 2) V) := by
  let A := {e : V ≃ₗ[ZMod 2] V // Function.Involutive e}
  let D := {f : V →ₗ[ZMod 2] V // f.comp f = 0}
  let code (e : A) : D := ⟨e.val.toLinearMap + LinearMap.id, by
    ext x
    change e.val (e.val x + x) + (e.val x + x) = 0
    rw [map_add, e.property x]
    calc
      (x + e.val x) + (e.val x + x) = (x + x) + (e.val x + e.val x) := by ac_rfl
      _ = 0 := by rw [binary_add_self x, binary_add_self (e.val x), zero_add]⟩
  have hcode : Function.Injective code := by
    intro e e' h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact add_right_cancel (congrArg (fun f : D => f.val x) h)
  let : Finite (V →ₗ[ZMod 2] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective code hcode).trans card_binary_square_zero_le_involutionSum

private theorem card_frattini_involutions_le_involutionSum {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) :
    Nat.card {f : MulAut (P ⧸ frattini P) // f ^ 2 = 1} ≤ binaryInvolutionSum (Group.rank P) := by
  let d := Group.rank P
  let W := Fin d → ZMod 2
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let t : MulAut (P ⧸ frattini P) ≃* Multiplicative (AddAut W) :=
    (MulAut.congr e).trans (MulAutMultiplicative W)
  let A := {f : MulAut (P ⧸ frattini P) // f ^ 2 = 1}
  let B := {e : W ≃ₗ[ZMod 2] W // Function.Involutive e}
  let code (a : A) : B :=
    ⟨LinearEquiv.ofBijective ((t a.val).toAdd.toAddMonoidHom.toZModLinearMap 2)
        (t a.val).toAdd.bijective, by
      have hs : t a.val * t a.val = 1 := by rw [← pow_two, ← map_pow, a.property, map_one]
      intro x
      exact congrArg (fun z : Multiplicative (AddAut W) => z.toAdd x) hs⟩
  have hinj : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    apply t.injective
    apply AddEquiv.ext
    intro x
    exact congrArg (fun z : B => z.val x) h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (W ≃ₗ[ZMod 2] W) := Finite.of_injective (fun e : W ≃ₗ[ZMod 2] W => (e : W → W))
    DFunLike.coe_injective
  have hdim : Module.finrank (ZMod 2) W = d := by
    change Module.finrank (ZMod 2) (Fin d → ZMod 2) = d
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcount := card_binary_involutive_linear_equiv_le_involutionSum (V := W)
  rw [hdim] at hcount
  exact (Nat.card_le_card_of_injective code hinj).trans hcount

/-- Bound the automorphisms with involutive Frattini action using the binary count. -/
theorem card_mulAut_frattini_involutive_le_involutionSum (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup 2 P) {n : ℕ} (hcard : Nat.card P = 2 ^ n) :
    Nat.card {f : MulAut P // frattiniQuotientMulAut P f ^ 2 = 1} ≤
      binaryInvolutionSum (Group.rank P) * 2 ^ (Group.rank P * (n - Group.rank P)) :=
  (card_preimage_frattiniQuotientMulAut_le P hP hcard _).trans
    (Nat.mul_le_mul_right _ (card_frattini_involutions_le_involutionSum hP))

end Erdos1160

/-- info: 'Erdos1160.card_mulAut_frattini_involutive_le_involutionSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_frattini_involutive_le_involutionSum
