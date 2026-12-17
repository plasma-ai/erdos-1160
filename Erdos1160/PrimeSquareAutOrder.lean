module

public import Erdos1160.PrimeSquareAndFifteen
public import Mathlib.GroupTheory.Sylow
import all Erdos1160.OrderTwicePrimeSquare
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Automorphism orders for groups of prime-square order

An elementary abelian group of rank two has the general linear group as
its automorphism group. The automorphism order in the cyclic case divides
that general linear group order.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The automorphisms of the elementary abelian group of rank two are the
invertible linear maps of the corresponding plane over `ZMod p`. -/
theorem card_mulAut_elementary_plane {p : ℕ} [Fact p.Prime] :
    Nat.card (MulAut (Multiplicative (ZMod p × ZMod p))) =
      (p ^ 2 - 1) * (p ^ 2 - p) := by
  let V := Fin 2 → ZMod p
  let W := ZMod p × ZMod p
  let e : AddAut V ≃ (V ≃ₗ[ZMod p] V) :=
    { toFun := fun f => { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap p).map_smul }
      invFun := LinearEquiv.toAddEquiv
      left_inv := fun f => AddEquiv.ext fun _ => rfl
      right_inv := fun f => LinearEquiv.ext fun _ => rfl }
  let eV : V ≃+ W := (LinearEquiv.finTwoArrow (ZMod p) (ZMod p)).toAddEquiv
  let eAut : AddAut W ≃ AddAut V :=
    { toFun := fun f => (eV.trans f).trans eV.symm
      invFun := fun f => (eV.symm.trans f).trans eV
      left_inv := fun f => AddEquiv.ext fun _ => by simp
      right_inv := fun f => AddEquiv.ext fun _ => by simp }
  let m : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ≃* (V ≃ₗ[ZMod p] V) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  calc
    _ = Nat.card (AddAut W) := Nat.card_congr AddEquiv.toMultiplicative.symm
    _ = Nat.card (AddAut V) := Nat.card_congr eAut
    _ = Nat.card (V ≃ₗ[ZMod p] V) := Nat.card_congr e
    _ = Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := Nat.card_congr m.toEquiv.symm
    _ = _ := by rw [Matrix.card_GL_field (𝔽 := ZMod p), ZMod.card, Fin.prod_univ_two]; simp

/-- The automorphism group of any group of order `p ^ 2` has order dividing
that of the general linear group of dimension two over `ZMod p`. -/
theorem card_mulAut_prime_square_dvd {K : Type} [Group K] [Finite K] {p : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ 2) :
    Nat.card (MulAut K) ∣ (p ^ 2 - 1) * (p ^ 2 - p) := by
  by_cases hcyclic : IsCyclic K
  · rw [IsCyclic.card_mulAut, hK, Nat.totient_prime_pow_succ hp 1, pow_one]
    rw [show p ^ 2 - p = p * (p - 1) by rw [pow_two, Nat.mul_sub_left_distrib, mul_one]]
    exact dvd_mul_left _ _
  · let : Fact p.Prime := ⟨hp⟩
    rcases order_prime_square_models hp (FiniteGrp.of K) hK with hc | he
    · obtain ⟨e⟩ := hc
      exact (hcyclic (e.isCyclic.mpr inferInstance)).elim
    · obtain ⟨e⟩ := he
      let eK : K ≃* Multiplicative (ZMod p × ZMod p) := e
      rw [Nat.card_congr (MulAut.congr eK).toEquiv, card_mulAut_elementary_plane]

/-- The order of a Sylow automorphism subgroup divides the corresponding
prime-power part of the order of the general linear group. -/
theorem card_sylow_mulAut_prime_square_dvd {K : Type} [Group K] [Finite K] {p q : ℕ}
    (hp : p.Prime) [Fact q.Prime] (hK : Nat.card K = p ^ 2) (S : Sylow q (MulAut K)) :
    Nat.card S ∣ q ^ ((p ^ 2 - 1) * (p ^ 2 - p)).factorization q := by
  let : Finite (MulAut K) := Finite.of_injective
    (fun e : MulAut K => (e : K → K)) DFunLike.coe_injective
  have hdiv := S.toSubgroup.card_subgroup_dvd_card.trans (card_mulAut_prime_square_dvd hp hK)
  have hlt : p < p ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
  have hpos : (p ^ 2 - 1) * (p ^ 2 - p) ≠ 0 :=
    (Nat.mul_pos (Nat.sub_pos_of_lt (hp.one_lt.trans hlt)) (Nat.sub_pos_of_lt hlt)).ne'
  obtain ⟨a, ha⟩ := S.isPGroup'.exists_card_eq
  rw [ha] at hdiv ⊢
  have hq : q.Prime := Fact.out
  exact pow_dvd_pow q ((hq.pow_dvd_iff_le_factorization hpos).mp hdiv)

/-- A Sylow two subgroup of the automorphism group at order twenty-five
has order at most thirty-two. -/
theorem card_sylow_two_mulAut_twenty_five_le {K : Type} [Group K] [Finite K]
    [Fact (Nat.Prime 2)] (hK : Nat.card K = 25) (S : Sylow 2 (MulAut K)) :
    Nat.card S ≤ 32 := by
  have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_five hK S
  have hpart : (2 : ℕ) ^ ((5 ^ 2 - 1) * (5 ^ 2 - 5)).factorization 2 = 32 := by decide +kernel
  rw [hpart] at hd
  exact Nat.le_of_dvd (by decide) hd

/-- A Sylow three subgroup of the automorphism group at order twenty-five
has order at most three. -/
theorem card_sylow_three_mulAut_twenty_five_le {K : Type} [Group K] [Finite K]
    [Fact (Nat.Prime 3)] (hK : Nat.card K = 25) (S : Sylow 3 (MulAut K)) :
    Nat.card S ≤ 3 := by
  have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_five hK S
  have hpart : (3 : ℕ) ^ ((5 ^ 2 - 1) * (5 ^ 2 - 5)).factorization 3 = 3 := by decide +kernel
  rw [hpart] at hd
  exact Nat.le_of_dvd (by decide) hd

/-- A Sylow two subgroup of the automorphism group at order forty-nine
has order at most thirty-two. -/
theorem card_sylow_two_mulAut_forty_nine_le {K : Type} [Group K] [Finite K]
    [Fact (Nat.Prime 2)] (hK : Nat.card K = 49) (S : Sylow 2 (MulAut K)) :
    Nat.card S ≤ 32 := by
  have hd := card_sylow_mulAut_prime_square_dvd (p := 7) (by decide) hK S
  have hpart : (2 : ℕ) ^ ((7 ^ 2 - 1) * (7 ^ 2 - 7)).factorization 2 = 32 := by decide +kernel
  rw [hpart] at hd
  exact Nat.le_of_dvd (by decide) hd

end Erdos1160

/-- info: 'Erdos1160.card_sylow_mulAut_prime_square_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_mulAut_prime_square_dvd
