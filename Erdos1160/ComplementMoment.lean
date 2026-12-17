module

public import Erdos1160.ComplementPairs
public import Erdos1160.InverterMoments
import all Erdos1160.ConjugatorColumns
import all Erdos1160.CyclicSylowInverseFusion
import Erdos1160.PairedPrimeEdgeMoment

/-! # A square condition for an averaged character column -/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]

local notation "R" => ZMod p

theorem complement_moments (hp : 2 < p) (P K : Subgroup G) [Fintype K]
    (hP : Nat.card P = p) (hK : K ≤ centralizer (P : Set G))
    (hC : Nat.card (centralizer (P : Set G)) = p * Nat.card K) (hc : ¬ p ∣ Nat.card K)
    (x t : G) (hxP : x ∈ P) (hx : orderOf x = p) (ht : orderOf t = 2)
    (f : Irr G → ℤ) (hf : ∀ χ, χ t = (f χ : ℂ))
    (a : R) (ha : a ≠ 0) :
    (∑ χ, (f χ : ℂ) * averageColumn K x χ a) = 0 ∧
      (∑ χ, (↑((p : ℤ) * Nat.card K * momentWeight (Nat.card G) χ.degreeNat (f χ)) : ℂ) *
        averageColumn K x χ a) =
        ((↑(Nat.card (reversingClass P t) * Nat.card (centralizer ({t} : Set G))) : ℂ) ^ 2) := by
  classical
  have hs := power_generates P hP x hxP hx a ha
  have hord : orderOf (x ^ a.val) = p :=
    (Nat.card_zpowers _).symm.trans (by rw [hs, hP])
  have hcomm (k : K) : Commute x k.val := mem_centralizer_iff.mp (hK k.property) x hxP
  obtain ⟨j, hj⟩ := extract_power K hc x hx hcomm
  have hlin (k : K) : (∑ χ, (f χ : ℂ) * χ (x ^ a.val * k.val)) = 0 := by
    have hdis : ¬ IsConj t (x ^ a.val * k.val) := by
      rintro ⟨g, hg⟩
      have hd := orderOf_pow_dvd (x := x ^ a.val * k.val) j
      rw [hj, hord, ← SemiconjBy.orderOf_eq (g : G) hg, ht] at hd
      exact (Nat.le_of_dvd (by decide) hd).not_gt hp
    have h := Irr.second_orthogonality t (x ^ a.val * k.val)
    rw [ite_eq_right hdis] at h
    simpa only [map_sum, map_mul, hf, map_intCast, starRingEnd_self_apply, map_zero] using
      congrArg (starRingEnd ℂ) h
  have hw (χ : Irr G) : (Nat.card G : ℂ) * (χ t ^ 2 / χ 1) =
      (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) := by
    obtain ⟨d, hd, hdvd⟩ := Irr.exists_degree_dvd_card χ
    have hed : χ.degreeNat = d := by exact_mod_cast χ.degreeNat_spec.symm.trans hd
    have hdiv' : (↑(Nat.card G / χ.degreeNat) : ℂ) * χ.degreeNat = Nat.card G := by
      exact_mod_cast Nat.div_mul_cancel (hed ▸ hdvd : χ.degreeNat ∣ Nat.card G)
    have hne : (χ.degreeNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.degreeNat_pos.ne'
    rw [hf, Irr.degreeNat_spec, momentWeight]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    field_simp
    linear_combination (f χ : ℂ) ^ 2 * hdiv'.symm
  let count (k : K) := MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
    (ConjClasses.mk (x ^ a.val * k.val))
  let C := Nat.card (centralizer ({t} : Set G))
  have hq (k : K) :
      (∑ χ, (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) * χ (x ^ a.val * k.val)) =
        (count k : ℂ) * C ^ 2 := by
    have h := class_square_complex_moment t (x ^ a.val * k.val)
    simpa only [hw, map_sum, map_mul, map_intCast, starRingEnd_self_apply, map_pow,
      map_natCast, count, C] using congrArg (starRingEnd ℂ) h
  constructor
  · simp only [averageColumn, mul_left_comm _ (Nat.card K : ℂ)⁻¹, ← mul_sum]
    apply mul_eq_zero_of_right
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero (fun k _ => hlin k)
  · have hK' : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hterm (χ : Irr G) :
        (↑((p : ℤ) * Nat.card K * momentWeight (Nat.card G) χ.degreeNat (f χ)) : ℂ) *
            averageColumn K x χ a =
          p * ∑ k : K, (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) *
            χ (x ^ a.val * k.val) := by
      rw [averageColumn, ← mul_sum]
      simp only [Int.cast_mul, Int.cast_natCast]
      field_simp
    rw [sum_congr rfl (fun χ _ => hterm χ), ← mul_sum, sum_comm]
    have hcount : p * ∑ k, count k = Nat.card (reversingClass P t) ^ 2 :=
      coset_square_count hp P K hP hK hC hc _ _ hord hs ht
    simp_rw [hq, ← sum_mul, ← mul_assoc, ← Nat.cast_sum, ← Nat.cast_mul, hcount]
    push_cast
    unfold C
    ring

end Erdos1160.CharacterRows
