module

public import Erdos1160.ConstantInvolution
public import Erdos1160.StrictPairedEdge
import all Erdos1160.CyclicSylowInverseFusion
import Erdos1160.SylowCore

/-!
# Involutions and inverse fusion at a Sylow subgroup of prime order

When the normalizer has twice the prime order, the strict trace
inequality makes the class square coefficient positive for every
involution. Each such coefficient must then equal the prime.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

theorem exists_central_involution {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hP : 1 < Nat.card P) :
    ∃ z : G, orderOf z = 2 ∧ (P : Subgroup G) ≤ Subgroup.centralizer ({z} : Set G) := by
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP
  let Z := Subgroup.center P
  let : Nontrivial Z := P.isPGroup'.center_nontrivial
  have hZpos : 1 < Nat.card Z := Finite.one_lt_card
  obtain ⟨k, hk⟩ := (P.isPGroup'.to_subgroup Z).exists_card_eq
  have hZd : 2 ∣ Nat.card Z := by
    cases k with
    | zero => simp [hk] at hZpos
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left 2 (2 ^ k)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Z) 2 hZd
  let t : G := ((z : P) : G)
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe (z : P)).trans
    ((Subgroup.orderOf_coe z).trans hz)
  refine ⟨t, ht, ?_⟩
  intro x hx
  have h := Subgroup.mem_center_iff.mp z.property (⟨x, hx⟩ : P)
  exact Subgroup.mem_centralizer_singleton_iff.mpr (congrArg (fun u : P => (u : G)) h)

theorem paired_involutions {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : Nat.card P = p) (hN : Nat.card (normalizer (P : Set G)) = 2 * p) :
    ∃ x : G, orderOf x = p ∧ centralizer ({x} : Set G) = zpowers x ∧
      ∀ t : G, orderOf t = 2 →
        MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x) = p ∧
        ∃ (d : ℕ) (b : ℤ), 2 ≤ d ∧ d ∣ Nat.card G ∧ d + 1 ∣ Nat.card G ∧
          (d : ℤ) ≡ b [ZMOD 4] ∧ -(d : ℤ) < b ∧ b < d ∧
          (Nat.card G : ℤ) * (d - b) ^ 2 =
            (p : ℤ) * Nat.card (centralizer ({t} : Set G)) ^ 2 * d * (d + 1) := by
  classical
  obtain ⟨x, hx, hcent, hfus⟩ := exists_generator_with_inverse_sylow_fusion hns P hP hN
  let R := zpowers x
  have hR : Nat.card R = p := (Nat.card_zpowers x).trans hx
  have hspan (a : ZMod p) (ha : a ≠ 0) := power_generates R hR x (mem_zpowers _) hx a ha
  have he : centralizer (R : Set G) = R := by
    have h := hcent 1 one_ne_zero
    rw [ZMod.val_one, pow_one] at h
    dsimp only [R]
    rw [show centralizer (zpowers x : Set G) = centralizer ({x} : Set G) by
      rw [zpowers_eq_closure, centralizer_closure]]
    symm
    exact eq_of_le_of_card_ge (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
      (by rw [h, Nat.card_zpowers, hx])
  refine ⟨x, hx, ?_, fun t ht => ?_⟩
  · simpa only [R, zpowers_eq_closure, centralizer_closure] using he
  obtain ⟨k, hk, hcoeff⟩ := constant_involution_coefficient hp R t ht hR he
  have hdisj (a : ZMod p) (ha : a ≠ 0) : ¬IsConj t (x ^ a.val) := by
    rintro ⟨g, hg⟩
    have hd := orderOf_pow_dvd (x := x) a.val
    rw [← SemiconjBy.orderOf_eq (g : G) hg, ht, hx] at hd
    exact ((Fact.out : p.Prime).odd_of_ne_two (by omega)).not_two_dvd_nat hd
  obtain ⟨d, b, hmin, hd, hd', hmod, hlo, hhi, heq⟩ :=
    strict_paired_prime_class_square_edge hp hns x t hx ht hcent hfus hdisj
      (fun a ha => hcoeff _ (hspan a ha))
  have hk' : k = p := by
    rcases Finset.mem_insert.mp hk with hk | hk
    · rw [hk] at heq
      have hne : (Nat.card G : ℤ) * (d - b) ^ 2 ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (Nat.card_pos (α := G)).ne')
          (pow_ne_zero _ (sub_ne_zero.mpr hhi.ne'))
      exact (hne (by simpa using heq)).elim
    · exact Finset.mem_singleton.mp hk
  rw [hk'] at heq
  exact ⟨(hcoeff x rfl).trans hk', d, b, hmin, hd, hd', hmod, hlo, hhi, heq⟩

end Erdos1160.CharacterRows
