module

public import Erdos1160.ClassSquareCentralizerBound
public import Erdos1160.FullPrimeNormalizerFusion
public import Erdos1160.PrimeClassSquareCoefficient

/-! # The inverter class at simple order 5040 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order5040

local instance order5040InverterPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem inverter_centralizer_dvd {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 5040)
    (P : Sylow 7 G) (hc : Nat.card (centralizer (P : Set G)) = 7) (t : G) (ht : orderOf t = 2) :
    Nat.card (centralizer ({t} : Set G)) ∣ 720 := by
  classical
  let C := centralizer ({t} : Set G)
  have hnot : ¬ 7 ∣ Nat.card C := by
    intro hd
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := C) 7 hd
    have hao : orderOf (a : G) = 7 := (orderOf_injective C.subtype C.subtype_injective a).trans ha
    let Q : Sylow 7 G := Sylow.ofCard (zpowers (a : G)) (by rw [Nat.card_zpowers, hao, hG]; decide +kernel)
    have htQ : t ∈ centralizer (Q : Set G) := by
      change t ∈ centralizer (zpowers (a : G) : Set G)
      rw [zpowers_eq_closure, centralizer_closure]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp a.property).symm
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq G Q P
    let c := (MulAut.conj u).toMonoidHom
    have huv : c '' (Q : Set G) = (P : Set G) := congrArg (fun S : Sylow 7 G => (S : Set G)) hu
    have hm := map_centralizer_le_centralizer_image (Q : Set G) c
    rw [huv] at hm
    have hd' := card_dvd_of_le hm
    rw [card_map_of_injective (show Function.Injective c from (MulAut.conj u).injective), hc] at hd'
    have h := ((centralizer (Q : Set G)).orderOf_dvd_natCard htQ).trans hd'
    rw [ht] at h
    exact (by decide : ¬ 2 ∣ 7) h
  have h := C.card_subgroup_dvd_card
  rw [hG] at h
  have test : ∀ d ∈ (5040 : ℕ).divisors, ¬ 7 ∣ d → d ∣ 720 := by decide +kernel
  exact test _ (Nat.mem_divisors.mpr ⟨h, by decide⟩) hnot

theorem seven_inverter_witness {G : Type*} [Group G] [Fintype G] (hG : Nat.card G = 5040)
    (P : Sylow 7 G) (hp : Nat.card P = 7) (hn : Nat.card (normalizer (P : Set G)) = 42)
    (hc : Nat.card (centralizer (P : Set G)) = 7) :
    ∃ x t : G, orderOf x = 7 ∧ orderOf t = 2 ∧
      (∀ a : ZMod 7, a ≠ 0 → IsConj x (x ^ a.val)) ∧
      Nat.card (centralizer ({x} : Set G)) = 7 ∧
      MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x) = 7 ∧
      6 ∣ Nat.card (centralizer ({t} : Set G)) ∧ Nat.card (centralizer ({t} : Set G)) ∣ 720 ∧
      0 < Nat.card (centralizer ({t} : Set G)) ∧ Nat.card (centralizer ({t} : Set G)) ≤ 70 := by
  obtain ⟨x, t, hx, hP, hC, hf, ht, hi, hd⟩ :=
    exists_generator_involution_of_full_prime_normalizer (by decide : 2 < 7) P.toSubgroup hp hn hc
  have hxc : Nat.card (centralizer ({x} : Set G)) = 7 := by rw [hC, hP, hp]
  have hk := classMulCoeff_square_eq_prime_of_inverts (by decide : 2 < 7) x t hx ht hi hC
  have hs := centralizer_sq_le_of_class_mul_coeff x t (hk.trans hxc.symm)
  rw [hG] at hs
  refine ⟨x, t, hx, ht, hf, hxc, hk, hd, inverter_centralizer_dvd hG P hc t ht, Nat.card_pos, ?_⟩
  by_contra! h
  have hl := Nat.pow_le_pow_left (show 71 ≤ Nat.card (centralizer ({t} : Set G)) by omega) 2
  omega

end Erdos1160.Order5040
