module

public import Erdos1160.Order1680SimpleNormalizers

import Erdos1160.NormalPrime
import Mathlib.Algebra.Field.ZMod
import all Erdos1160.CyclicSylowInverseFusion

/-! # Multipliers for a Sylow subgroup of prime order -/

@[expose] public section

open Subgroup Finset

namespace Erdos1160.CharacterRows

/-- On a Sylow group of prime order, the image of the normalizer acts by
multiplication. This action determines conjugacy between nonidentity powers. -/
theorem prime_sylow_multipliers {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hp : Nat.card P = p) :
    ∃ x : G, x ∈ P ∧ orderOf x = p ∧ ∃ U : Finset (ZMod p), 0 ∉ U ∧ 1 ∈ U ∧
      U.card = Nat.card P.toSubgroup.normalizerMonoidHom.range ∧
      (∀ a : ZMod p, a ≠ 0 →
        centralizer ({x ^ a.val} : Set G) = centralizer (P : Set G)) ∧
      ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
        (IsConj (x ^ a.val) (x ^ b.val) ↔ ∃ v ∈ U, b = v * a) := by
  classical
  let e : P ≃* CyclicPrime p := mulEquivOfPrimeCardEq hp
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let z (r : ZMod p) : P := e.symm (Multiplicative.ofAdd r)
  have hzinj : Function.Injective z := e.symm.injective.comp Multiplicative.ofAdd.injective
  let x₀ := z 1
  let x : G := x₀
  have hpow (r : ZMod p) (n : ℕ) : z (r * n) = z r ^ n := by
    change e.symm (Multiplicative.ofAdd (r * n)) = e.symm (Multiplicative.ofAdd r) ^ n
    rw [← map_pow]
    apply congrArg e.symm
    apply Multiplicative.toAdd.injective
    change r * n = n • r
    rw [nsmul_eq_mul, mul_comm]
  have hz (r : ZMod p) : z r = x₀ ^ r.val := by
    simpa only [ZMod.natCast_zmod_val, one_mul] using hpow 1 r.val
  have hx₀ : orderOf x₀ = p := by
    apply orderOf_eq_prime
    · have h := pow_card_eq_one' (x := x₀)
      have hp' : Nat.card (↥P) = p := hp
      rwa [hp'] at h
    · intro h
      have hz0 : z 0 = (1 : P) := by simpa using hz 0
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (hzinj (h.trans hz0.symm))
  have hx : orderOf x = p := (Subgroup.orderOf_coe x₀).trans hx₀
  let f := P.toSubgroup.normalizerMonoidHom
  let A := f.range
  let coeff (v : A) : ZMod p := Multiplicative.toAdd (e (v.val x₀))
  have heval (v : A) : v.val x₀ = z (coeff v) := (e.symm_apply_apply _).symm
  have hact (v : A) (a : ZMod p) : v.val (z a) = z (coeff v * a) := by
    rw [hz a, map_pow, heval v, ← hpow, ZMod.natCast_zmod_val]
  let m : A →* ZMod p := {
    toFun := coeff
    map_one' := by change Multiplicative.toAdd (e (z 1)) = 1; simp [z]
    map_mul' := fun v w => by
      apply hzinj
      rw [← heval (v * w), ← hact v (coeff w), ← heval w]
      rfl }
  let : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let : Fintype A := Fintype.ofFinite _
  have hi : Function.Injective coeff := by
    intro v w h
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    let a : ZMod p := Multiplicative.toAdd (e y)
    have hy : z a = y := e.symm_apply_apply _
    rw [← hy, hact, hact, h]
  have hspan (a : ZMod p) (ha : a ≠ 0) := power_generates P.toSubgroup hp x x₀.property hx a ha
  refine ⟨x, x₀.property, hx, univ.image coeff, ?_, ?_, ?_, ?_, ?_⟩
  · rintro hv
    obtain ⟨v, _, hv⟩ := mem_image.mp hv
    have hzero : m v = 0 := hv
    exact zero_ne_one (α := ZMod p) (by
      rw [← map_one m, ← mul_inv_cancel v, map_mul, hzero, zero_mul])
  · exact mem_image.mpr ⟨1, mem_univ _, map_one m⟩
  · rw [card_image_of_injective _ hi, card_univ, Nat.card_eq_fintype_card]
  · intro a ha
    have he : centralizer ({x ^ a.val} : Set G) = centralizer (P.toSubgroup : Set G) := by
      rw [← hspan a ha, zpowers_eq_closure, centralizer_closure]
    exact he
  intro a b ha hb
  constructor
  · rintro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    have hh : MulAut.conj g (x ^ a.val) = x ^ b.val := hg
    have hgn : g ∈ normalizer (P : Set G) := by
      apply mem_normalizer_iff_map_conj_eq.mpr
      calc
        P.toSubgroup.map (MulAut.conj g).toMonoidHom =
            (zpowers (x ^ a.val)).map (MulAut.conj g).toMonoidHom :=
          congrArg (fun H : Subgroup G => H.map (MulAut.conj g).toMonoidHom) (hspan a ha).symm
        _ = zpowers (x ^ b.val) := by rw [MonoidHom.map_zpowers]; exact congrArg zpowers hh
        _ = P.toSubgroup := hspan b hb
    let v := f.rangeRestrict ⟨g, hgn⟩
    have hrel : v.val (z a) = z b := by rw [hz a, hz b]; exact Subtype.ext hh
    have he := hzinj ((hact v a).symm.trans hrel)
    exact ⟨coeff v, mem_image_of_mem _ (mem_univ v), he.symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨v, _, rfl⟩ := mem_image.mp hc
    obtain ⟨n, hnv⟩ := v.property
    have he := hact v a
    rw [hz a, hz (coeff v * a), ← hnv] at he
    exact isConj_iff.mpr ⟨n.val, congrArg Subtype.val he⟩

end Erdos1160.CharacterRows
