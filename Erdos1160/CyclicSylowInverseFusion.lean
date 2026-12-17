module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow

import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.Order1040SylowFixedPoints

/-!
# Inverse fusion for cyclic Sylow subgroups

If a simple group has a prime-order Sylow subgroup with normalizer of order twice
the prime, every nonidentity element of the Sylow subgroup has that subgroup as
centralizer and fuses inside the subgroup only with its inverse.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem power_injective {G : Type*} [Group G] {p : ℕ} [NeZero p] (x : G) (hx : orderOf x = p) :
    Function.Injective (fun a : ZMod p => x ^ a.val) := by
  intro a b h
  have hm := pow_eq_pow_iff_modEq.mp h
  rw [hx] at hm
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff a.val b.val p).2 hm

private theorem power_neg {G : Type*} [Group G] {p : ℕ} [NeZero p] (x : G) (hx : orderOf x = p)
    (a : ZMod p) (ha : a ≠ 0) : x ^ (-a).val = (x ^ a.val)⁻¹ := by
  let : NeZero a := ⟨ha⟩
  have hv : (-a).val + a.val = p := by rw [ZMod.val_neg_of_ne_zero, Nat.sub_add_cancel (ZMod.val_lt a).le]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, hv, ← hx, pow_orderOf_eq_one]

private theorem power_generates {G : Type*} [Group G] [Finite G] {p : ℕ} [NeZero p] [Fact p.Prime]
    (P : Subgroup G) (hP : Nat.card P = p) (x : G) (hxP : x ∈ P) (hx : orderOf x = p)
    (a : ZMod p) (ha : a ≠ 0) : zpowers (x ^ a.val) = P := by
  have hne : x ^ a.val ≠ 1 := by
    intro he
    apply ha
    apply power_injective x hx
    simpa using he
  have hd : orderOf (x ^ a.val) ∣ p := hx ▸ orderOf_pow_dvd (x := x) a.val
  have hord := ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))
  exact eq_of_le_of_card_ge (zpowers_le.mpr (P.pow_mem hxP _)) (by rw [Nat.card_zpowers, hord, hP])

/-- A prime-order Sylow subgroup with normalizer of order twice the prime
supplies a generator whose nonidentity powers fuse only up to inversion. -/
theorem exists_generator_with_inverse_sylow_fusion {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (hn : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : Nat.card P = p) (hN : Nat.card (normalizer (P : Set G)) = 2 * p) :
    ∃ x : G, orderOf x = p ∧
      (∀ a : ZMod p, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = p) ∧
      (∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
        (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) := by
  classical
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hn P hP
  rw [hN] at hprod
  have hdp : Nat.card f.range ∣ 2 * p := hprod ▸ dvd_mul_left _ _
  have hdp' : Nat.card f.range ∣ 2 * (p - 1) :=
    (dvd_mul_left _ _).trans (Nat.mul_dvd_mul_left 2 hd)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd2 : Nat.card f.range ∣ 2 := by
    have hm : 2 * p - 2 * (p - 1) = 2 := by omega
    exact hm ▸ Nat.dvd_sub hdp hdp'
  change 1 < Nat.card f.range at hlt
  have htwo := ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left (by omega : _ ≠ 1)
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = 2 * p at hprod
  rw [htwo] at hprod
  have hC : Nat.card (centralizer (P : Set G)) = p := by omega
  obtain ⟨xP, hxP⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  let x : G := xP
  have hx : orderOf x = p := (Subgroup.orderOf_coe xP).trans hxP
  have hspan (a : ZMod p) (ha : a ≠ 0) := power_generates P.toSubgroup hP x xP.property hx a ha
  have hsq (n : normalizer (P : Set G)) : (f n) ^ 2 = 1 := by
    have h := pow_card_eq_one' (x := f.rangeRestrict n)
    rw [htwo] at h
    exact congrArg Subtype.val h
  have hinv (n : normalizer (P : Set G)) (hne : f n ≠ 1) (y : P) :
      (f n) y = y⁻¹ :=
    prime_automorphism_eq_inv_of_square_eq_one hP (f n) (hsq n) hne y
  refine ⟨x, hx, ?_, ?_⟩
  · intro a ha
    have he : centralizer ({x ^ a.val} : Set G) = centralizer (P.toSubgroup : Set G) := by
      rw [← hspan a ha, zpowers_eq_closure, centralizer_closure]
    rw [he]
    exact hC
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
    let n : normalizer (P : Set G) := ⟨g, hgn⟩
    let y : P := ⟨x ^ a.val, P.pow_mem xP.property _⟩
    by_cases he : f n = 1
    · left
      have hy : (f n) y = y := by simp only [he, MulAut.one_apply]
      have hy' : MulAut.conj g (x ^ a.val) = x ^ a.val := congrArg Subtype.val hy
      exact (power_injective x hx) (hh.symm.trans hy')
    · right
      have hy : MulAut.conj g (x ^ a.val) = (x ^ a.val)⁻¹ := congrArg Subtype.val (hinv n he y)
      exact (power_injective x hx) ((hh.symm.trans hy).trans (power_neg x hx a ha).symm)
  · rintro (rfl | rfl)
    · exact IsConj.refl _
    let : Nontrivial f.range := Finite.one_lt_card_iff_nontrivial.mp (by rw [htwo]; decide)
    obtain ⟨v, hv⟩ := exists_ne (1 : f.range)
    obtain ⟨n, hn'⟩ := v.property
    have hne : f n ≠ 1 := fun he => hv (Subtype.ext (hn'.symm.trans he))
    let y : P := ⟨x ^ a.val, P.pow_mem xP.property _⟩
    have hy : MulAut.conj (n : G) (x ^ a.val) = (x ^ a.val)⁻¹ := congrArg Subtype.val (hinv n hne y)
    exact isConj_iff.mpr ⟨n.val, hy.trans (power_neg x hx a ha).symm⟩

end Erdos1160
