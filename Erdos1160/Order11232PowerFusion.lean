module

public import Erdos1160.Order11232SylowStructure
import Erdos1160.NormalPrime
import all Erdos1160.CyclicSylowInverseFusion
import Mathlib.Algebra.Field.ZMod

/-!
# The two Sylow thirteen fusion classes at order 11232
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order11232

/-- In a hypothetical nonsolvable simple group, the two sets of six nonidentity
powers are exactly the two fusion classes. -/
theorem exists_generator_with_sixfold_fusion (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11232) (hn : ¬ Group.IsSolvable G) :
    ∃ x : G, orderOf x = 13 ∧
      (∀ a : ZMod 13, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 13) ∧
      (∀ a b : ZMod 13, a ≠ 0 → b ≠ 0 → (IsConj (x ^ a.val) (x ^ b.val) ↔ a ^ 6 = b ^ 6)) := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  obtain ⟨hp, hN, _⟩ := thirteen_structure hG hn P
  have hC := thirteen_centralizer hG hn P
  obtain ⟨hprod, _, _⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hp
  rw [hC,hN] at hprod
  have h6 : Nat.card P.toSubgroup.normalizerMonoidHom.range = 6 := by omega
  let e : P ≃* CyclicPrime 13 := mulEquivOfPrimeCardEq hp (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let z (r : ZMod 13) : P := e.symm (Multiplicative.ofAdd r)
  have hzinj : Function.Injective z := e.symm.injective.comp Multiplicative.ofAdd.injective
  let x₀ := z 1
  let x : G := x₀
  have hpow (r : ZMod 13) (n : ℕ) : z (r * n) = z r ^ n := by
    change e.symm (Multiplicative.ofAdd (r * n)) = e.symm (Multiplicative.ofAdd r) ^ n
    rw [← map_pow]
    apply congrArg e.symm
    apply Multiplicative.toAdd.injective
    change r * n = n • r
    rw [nsmul_eq_mul, mul_comm]
  have hz (r : ZMod 13) : z r = x₀ ^ r.val := by simpa only [ZMod.natCast_zmod_val, one_mul] using hpow 1 r.val
  have hx₀ : orderOf x₀ = 13 := by
    apply orderOf_eq_prime
    · have h := pow_card_eq_one' (x := x₀)
      have hp' : Nat.card (↥P) = 13 := hp
      rwa [hp'] at h
    · intro h
      have hz0 : z 0 = (1 : P) := by simpa using hz 0
      exact (by decide : (1 : ZMod 13) ≠ 0) (hzinj (h.trans hz0.symm))
  have hx : orderOf x = 13 := (Subgroup.orderOf_coe x₀).trans hx₀
  let f := P.toSubgroup.normalizerMonoidHom
  let A := f.range
  let coeff (v : A) : ZMod 13 := Multiplicative.toAdd (e (v.val x₀))
  have heval (v : A) : v.val x₀ = z (coeff v) := (e.symm_apply_apply _).symm
  have hact (v : A) (a : ZMod 13) : v.val (z a) = z (coeff v * a) := by
    rw [hz a, map_pow, heval v, ← hpow, ZMod.natCast_zmod_val]
  let m : A →* ZMod 13 := {
    toFun := coeff
    map_one' := by change Multiplicative.toAdd (e (z 1)) = 1; simp [z]
    map_mul' := fun v w => by
      apply hzinj
      rw [← heval (v * w), ← hact v (coeff w), ← heval w]
      rfl }
  have hm (v : A) : (m v) ^ 6 = 1 := by
    have hp : v ^ 6 = 1 := h6 ▸ pow_card_eq_one' (x := v)
    rw [← map_pow, hp, map_one]
  let mult (v : A) : {a : ZMod 13 // a ^ 6 = 1} := ⟨m v, hm v⟩
  have hi : Function.Injective mult := by
    intro v w h
    have hc : coeff v = coeff w := congrArg Subtype.val h
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    let a : ZMod 13 := Multiplicative.toAdd (e y)
    have hy : z a = y := e.symm_apply_apply _
    rw [← hy, hact, hact, hc]
  have hcod : Nat.card {a : ZMod 13 // a ^ 6 = 1} = 6 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have hsur := ((Nat.bijective_iff_injective_and_card mult).mpr ⟨hi, h6.trans hcod.symm⟩).surjective
  have hspan (a : ZMod 13) (ha : a ≠ 0) := power_generates P.toSubgroup hp x x₀.property hx a ha
  refine ⟨x, hx, ?_, ?_⟩
  · intro a ha
    have he : centralizer ({x ^ a.val} : Set G) = centralizer (P.toSubgroup : Set G) := by
      rw [← hspan a ha, zpowers_eq_closure, centralizer_closure]
    exact he ▸ hC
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
    rw [← he, mul_pow, show coeff v ^ 6 = 1 from hm v, one_mul]
  · intro h
    have hratio : (b / a) ^ 6 = 1 := by rw [div_pow, ← h, div_self (pow_ne_zero _ ha)]
    obtain ⟨v, hv⟩ := hsur ⟨b / a, hratio⟩
    obtain ⟨n, hnv⟩ := v.property
    have hv' : coeff v = b / a := congrArg Subtype.val hv
    have he := hact v a
    rw [hv', div_mul_cancel₀ _ ha, hz a, hz b, ← hnv] at he
    exact isConj_iff.mpr ⟨n.val, congrArg Subtype.val he⟩

end Erdos1160.Order11232
