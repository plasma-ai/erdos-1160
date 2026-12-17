module

public import Erdos1160.CyclicSylowInverseFusion
public import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.CyclicSylowInverseFusion
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.SylowCore

/-! # Triple fusion on a Sylow nineteen subgroup at order 5472 -/

@[expose] public section

open Subgroup

namespace Erdos1160

local instance order5472TripleFusionPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem order5472_sylow_nineteen (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 5472) (hns : ¬ Group.IsSolvable G) (P : Sylow 19 G) :
    Nat.card P = 19 ∧ Nat.card (normalizer (P : Set G)) = 57 := by
  have hp : Nat.card P = 19 ∧ P.index = 288 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)
  have hd : Nat.card (Sylow 19 G) ∣ 288 := hp.2 ▸ P.card_dvd_index
  have hc : ∀ k ∈ (288 : ℕ).divisors, k ≡ 1 [MOD 19] → k = 1 ∨ k = 96 := by decide +kernel
  have hcount := (hc _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 19 G)).resolve_left
    (false_of_unique_prime_sylow hns P hp.1)
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hcount, hG] at h
  exact ⟨hp.1, by omega⟩

private theorem power_mul_nineteen {G : Type*} [Group G] (x : G) (hx : orderOf x = 19)
    (k a : ZMod 19) : x ^ (k * a).val = (x ^ k.val) ^ a.val := by
  rw [← pow_mul]
  apply pow_eq_pow_iff_modEq.mpr
  rw [hx]
  apply (ZMod.natCast_eq_natCast_iff _ _ 19).mp
  simp

/-- In a nonsolvable simple group of order 5472 the nonzero powers of a Sylow generator
have centralizer 19 and fuse in orbits of multiplication by 7 modulo 19. -/
theorem exists_order5472_triple_fusion (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5472)
    (hns : ¬ Group.IsSolvable G) :
    ∃ x : G, orderOf x = 19 ∧
      (∀ a : ZMod 19, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 19) ∧
      ∀ a b : ZMod 19, a ≠ 0 → b ≠ 0 →
        (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = 7 * a ∨ b = 11 * a) := by
  classical
  let P : Sylow 19 G := default
  obtain ⟨hP, hN⟩ := order5472_sylow_nineteen G hG hns P
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = _ at hprod
  rw [hN] at hprod
  have hd57 : Nat.card f.range ∣ 57 := hprod ▸ dvd_mul_left _ _
  change Nat.card f.range ∣ 19 - 1 at hd
  have hd3 : Nat.card f.range ∣ 3 := Nat.dvd_gcd hd57 hd
  change 1 < Nat.card f.range at hlt
  have hthree := ((Nat.dvd_prime Nat.prime_three).mp hd3).resolve_left (by omega : _ ≠ 1)
  rw [hthree] at hprod
  have hC : Nat.card (centralizer (P : Set G)) = 19 := by omega
  obtain ⟨xP, hxP⟩ := exists_prime_orderOf_dvd_card' (G := P) 19 (by rw [hP])
  let x : G := xP
  have hx : orderOf x = 19 := (Subgroup.orderOf_coe xP).trans hxP
  let e (a : ZMod 19) : P := xP ^ a.val
  have he : Function.Bijective e := (Nat.bijective_iff_injective_and_card e).mpr
    ⟨power_injective xP hxP, (Nat.card_zmod 19).trans hP.symm⟩
  choose k hk using fun n : normalizer (P : Set G) => he.surjective (f n xP)
  have hact (n : normalizer (P : Set G)) (a : ZMod 19) : f n (e a) = e (k n * a) := by
    change f n (xP ^ a.val) = xP ^ (k n * a).val
    rw [map_pow, ← hk n, power_mul_nineteen xP hxP]
  have hcubic (n : normalizer (P : Set G)) : (k n) ^ 3 = 1 := by
    have hcube : (f n) ^ 3 = 1 := by
      have h := pow_card_eq_one' (x := f.rangeRestrict n)
      rw [hthree] at h
      exact congrArg Subtype.val h
    have h := congrArg (fun u : MulAut P => u (e 1)) hcube
    change ((f n) ^ 3) (e 1) = (1 : MulAut P) (e 1) at h
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] at h
    rw [hact, hact, hact] at h
    simpa [pow_succ, mul_assoc] using he.injective h
  have hcases (n : normalizer (P : Set G)) : k n = 1 ∨ k n = 7 ∨ k n = 11 :=
    (by decide +kernel : ∀ s : ZMod 19, s ^ 3 = 1 → s = 1 ∨ s = 7 ∨ s = 11) _ (hcubic n)
  have hmove (n : normalizer (P : Set G)) (a : ZMod 19) :
      IsConj (x ^ a.val) (x ^ (k n * a).val) :=
    isConj_iff.mpr ⟨n.val, congrArg Subtype.val (hact n a)⟩
  have hspan (a : ZMod 19) (ha : a ≠ 0) := power_generates P.toSubgroup hP x xP.property hx a ha
  refine ⟨x, hx, ?_, ?_⟩
  · intro a ha
    have h : centralizer ({x ^ a.val} : Set G) = centralizer (P.toSubgroup : Set G) := by
      rw [← hspan a ha, zpowers_eq_closure, centralizer_closure]
    rwa [h]
  intro a b ha hb
  constructor
  · intro h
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
    have hm : MulAut.conj g (x ^ a.val) = x ^ (k n * a).val := congrArg Subtype.val (hact n a)
    have heq := (power_injective x hx) (hh.symm.trans hm)
    rcases hcases n with h | h | h
    · exact Or.inl (by simpa only [h, one_mul] using heq)
    · exact Or.inr (Or.inl (by simpa only [h] using heq))
    · exact Or.inr (Or.inr (by simpa only [h] using heq))
  · intro hab
    let : Nontrivial f.range := Finite.one_lt_card_iff_nontrivial.mp hlt
    obtain ⟨v, hv⟩ := exists_ne (1 : f.range)
    obtain ⟨n, hn⟩ := v.property
    have hkne : k n ≠ 1 := by
      intro hk1
      apply hv
      apply Subtype.ext
      rw [← hn]
      apply MulEquiv.ext
      intro y
      obtain ⟨j, rfl⟩ := he.surjective y
      change (f n) (e j) = e j
      simpa only [hk1, one_mul] using hact n j
    have h₁ := hmove n a
    have h₂ := h₁.trans (hmove n (k n * a))
    rw [← mul_assoc] at h₂
    have hboth : IsConj (x ^ a.val) (x ^ (7 * a).val) ∧
        IsConj (x ^ a.val) (x ^ (11 * a).val) := by
      rcases (hcases n).resolve_left hkne with hk7 | hk11
      · rw [hk7, show (7 : ZMod 19) * 7 = 11 by decide] at h₂
        exact ⟨hk7 ▸ h₁, h₂⟩
      · rw [hk11, show (11 : ZMod 19) * 11 = 7 by decide] at h₂
        exact ⟨h₂, hk11 ▸ h₁⟩
    rcases hab with rfl | rfl | rfl
    · exact IsConj.refl _
    · exact hboth.1
    · exact hboth.2

end Erdos1160

/-- info: 'Erdos1160.exists_order5472_triple_fusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order5472_triple_fusion
