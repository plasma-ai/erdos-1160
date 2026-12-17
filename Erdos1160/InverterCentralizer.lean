module

public import Erdos1160.PrimeClassSquareCoefficient
import Erdos1160.Order1040SylowFixedPoints

/-! # The centralizer of an involution in a Sylow normalizer -/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

theorem inverter_centralizer_dvd {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hp : ¬ 2 ∣ p) (P : Subgroup G) (hP : Nat.card P = p)
    (hC : Nat.card (centralizer (P : Set G)) = p)
    (y : normalizer (P : Set G)) (hy : orderOf y = 2)
    (hc : ¬ p ∣ Nat.card (centralizer ({y.val} : Set G))) :
    Nat.card (normalizer (P : Set G)) / p ∣ Nat.card (centralizer ({y.val} : Set G)) := by
  let N := normalizer (P : Set G)
  let H := centralizer ({y} : Set N)
  let D := centralizer ({y.val} : Set G)
  let e : H →* D := (N.subtype.comp H.subtype).codRestrict D (fun z => by
    apply mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp z.property))
  have hd : Nat.card H ∣ Nat.card D := card_dvd_of_injective e
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : D => z.val) he)))
  have hinv (z : N) (hz : orderOf z = 2) : InvertsSubgroup z.val P := by
    have hz' := (Subgroup.orderOf_coe z).trans hz
    apply (involution_centralizes_or_inverts_prime_subgroup P hP
      (hz' ▸ pow_orderOf_eq_one z.val) z.property).resolve_left
    intro h
    have h₂ := (centralizer (P : Set G)).orderOf_dvd_natCard h
    rw [hz', hC] at h₂
    exact hp h₂
  let X := (ConjClasses.mk y).carrier
  have hm (z : X) : z.val.val * y.val ∈ centralizer (P : Set G) := by
    have hz : orderOf z.val = 2 := by
      obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp z.property)).symm
      rw [← hg]
      exact ((MulAut.conj g).orderOf_eq y).trans hy
    apply mem_centralizer_iff.mpr
    intro x hx
    have h : MulAut.conj (z.val.val * y.val) x = x := by
      rw [map_mul, MulAut.mul_apply]
      have h₁ : MulAut.conj y.val x = x⁻¹ := hinv y hy x hx
      have h₂ : MulAut.conj z.val.val x = x⁻¹ := hinv z.val hz x hx
      rw [h₁, map_inv, h₂, inv_inv]
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  let f : X → centralizer (P : Set G) := fun z => ⟨_, hm z⟩
  have hle : Nat.card X ≤ p := (Nat.card_le_card_of_injective f
    (fun _ _ he => Subtype.ext (Subtype.ext
      (mul_right_cancel (congrArg Subtype.val he))))).trans_eq hC
  have heq : Nat.card X * Nat.card H = Nat.card N :=
    ConjClasses.nat_card_carrier_mul_card_centralizer y
  have hpN : p ∣ Nat.card N := hP ▸ card_dvd_of_le le_normalizer
  rw [← heq] at hpN
  have hpx := ((Fact.out : p.Prime).dvd_mul.mp hpN).resolve_right (fun h => hc (h.trans hd))
  let : Nonempty X := ⟨⟨y, ConjClasses.mem_carrier_mk⟩⟩
  have hx := le_antisymm hle (Nat.le_of_dvd Nat.card_pos hpx)
  change Nat.card N / p ∣ Nat.card D
  rw [← heq, hx, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  exact hd

end Erdos1160.CharacterRows
