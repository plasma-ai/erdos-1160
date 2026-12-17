module

public import Erdos1160.ConjugatorColumns
public import Erdos1160.ExceptionalFusion
public import Erdos1160.InvolutionDegreeRestriction
public import Erdos1160.PrimeFusionElement

import all Erdos1160.PrimeDegreeBasics

/-! # Degree equations from a Sylow subgroup of prime order -/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

/-- If the residue is nonzero, it determines the degree modulo the Sylow prime.
A nontrivial complement then imposes a lower bound. A positive value
of `b` denotes a degree excluded by the involution class. -/
def DegreeResidue (p c b d : ℕ) (v : ℤ) : Prop :=
  (p : ℤ) ∣ v ∨ (p : ℤ) ∣ (d : ℤ) - v ∧ (c = 1 ∨ 2 * p ≤ d) ∧ d ≠ b

instance (p c b d : ℕ) (v : ℤ) : Decidable (DegreeResidue p c b d v) := by
  unfold DegreeResidue
  infer_instance

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

/-- For the actual normalizer index and centralizer complement the character
degrees satisfy two scalar equations and a congruence at each character. -/
theorem prime_character_constraints [DecidableEq (Irr G)] (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : Nat.card P = p) :
    ∃ t c : ℕ, 1 < t ∧ t ∣ p - 1 ∧
      Nat.card (normalizer (P : Set G)) = p * c * t ∧
      Nat.card (centralizer (P : Set G)) = p * c ∧
      ∃ (v : Irr G → ℤ) (s h : ℤ) (D : ℕ) (E : Finset (Irr G)),
        (s = 1 ∨ s = -1) ∧ v Irr.one = 1 ∧ Irr.one ∉ E ∧ E.card * t = p - 1 ∧
        (∀ z ∈ E, z.degreeNat = D ∧ v z = h) ∧
        (∑ z, v z ^ 2) + 2 * s * h = t ∧
        (∑ z, (z.degreeNat : ℤ) * v z) + (D : ℤ) * s = 0 ∧
        ∃ u ∈ (Nat.card G).divisors, ∃ f : Irr G → ℤ,
          (u : ℤ) * (∑ z, f z ^ 2) ≤ Nat.card G ∧
          (2 ∣ c → ∀ a : ℕ, 2 ^ a ∣ Nat.card (normalizer (P : Set G)) →
            2 ^ a * u ∣ Nat.card G) ∧
          (∀ z, z ≠ Irr.one → 2 ∣ c →
            ¬ (p : ℤ) ∣ (v z - if z ∈ E then t * s else 0) →
              TraceAtInvolution p u z.degreeNat (f z)) ∧
          ∀ b, (b = 0 ∨ 2 ∣ c ∧ ¬ InvolutionValue (Nat.card G) p u b) →
          ∀ z, z ≠ Irr.one → DegreeResidue p c b z.degreeNat
            (v z - if z ∈ E then t * s else 0) := by
  classical
  obtain ⟨K, hK, hC, hc, hN⟩ :=
    prime_centralizer_complement P.toSubgroup hP P.not_dvd_index
  let : Fintype K := Fintype.ofFinite _
  obtain ⟨x, hxP, hx, U, hU, h1, hu, hcent, hfus⟩ := prime_sylow_multipliers P hP
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [← hu] at hprod hd hlt
  have hNc : Nat.card (normalizer (P : Set G)) = p * (Nat.card K * U.card) := by
    rw [← hprod, ← mul_assoc, ← hC]
    rfl
  have hG : Nat.card G = p * (Nat.card K * U.card) * Nat.card (Sylow p G) := by
    rw [← hNc, P.card_eq_index_normalizer, card_mul_index]
  have ht : ¬ p ∣ Nat.card K * U.card := by
    intro h
    have hlt' := Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      ((((Fact.out : p.Prime).dvd_mul.mp h).resolve_left hc).trans hd)
    have := (Fact.out : p.Prime).pos
    omega
  have hcomm (k : K) : Commute x k.val :=
    mem_centralizer_iff.mp (hK k.property) x hxP
  let T (χ : Irr G) (a : R) := averageColumn K x χ a
  choose m hm using fun χ : Irr G => exists_average_expansion K x hx hcomm χ
  have hcard : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hA (χ : Irr G) : ∑ k : K, χ k.val = (Nat.card K : ℂ) * ↑(∑ j, m χ j) := by
    have h := hm χ 0
    simp only [averageColumn, ZMod.val_zero, pow_zero, one_mul, phase_zero_right, mul_one] at h
    rw [Nat.cast_sum, ← h, mul_inv_cancel_left₀ hcard]
  have hcol (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, T χ a * starRingEnd ℂ (T χ b) =
        ∑ u ∈ U, if a = u * b then (p : ℂ) else 0 := by
    unfold T
    rw [average_column_inner P.toSubgroup K hP hc hN x hxP hx hcomm ha hb,
      Irr.second_orthogonality, hcent a ha, ← column_sum U hb]
    have he : IsConj (x ^ a.val) (x ^ b.val) ↔ ∃ u ∈ U, a = u * b :=
      isConj_comm.trans (hfus b a hb ha)
    have hC' : Nat.card (centralizer (P : Set G)) = p * Nat.card K := hC
    simp only [he, hC', Nat.cast_mul]
    split
    · field_simp
    · rw [mul_zero]
  have hid (a : R) (ha : a ≠ 0) : ∑ χ, (χ.degreeNat : ℂ) * T χ a = 0 :=
    average_column_degree K hc x hx hcomm ha
  have he (a : R) : T Irr.one a = 1 := by
    simp only [T, averageColumn, Irr.one_apply, sum_const, card_univ, nsmul_eq_mul,
      mul_one, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hcard]
  let : Nonempty (Irr G) := ⟨Irr.one⟩
  obtain ⟨v, s, h, D, E, hs, he', hE, hk, hfix, hn, hw, hmod⟩ :=
    exceptional_fusion U hU h1 T m Irr.degreeNat Irr.degreeNat_pos hm hcol hid Irr.one he
  obtain ⟨u, hu, f, hsum, hdiv, ht'⟩ :=
    complement_involution_value hns P.toSubgroup K hP hK hN hNc hG (card_sylow_modEq_one p G) ht hc
  refine ⟨U.card, Nat.card K, hlt, hd, by rw [hNc, mul_assoc], hC, v, s, h, D, E,
    hs, he', hE, hk, hfix, hn, hw, u, hu, f, hsum, hdiv, ?_, ?_⟩
  · intro z hz h₂ hv
    refine ht' h₂ z hz _ ?_ (hA z)
    intro ha
    exact hv (by simpa using dvd_sub (Int.natCast_dvd_natCast.mpr ha) (hmod z))
  intro b hb z hz
  have hm' := hmod z
  by_cases ha : p ∣ ∑ j, m z j
  · left
    simpa using dvd_sub (Int.natCast_dvd_natCast.mpr ha) hm'
  obtain ⟨hd', hlo⟩ := fixed_degree_constraints hns P.toSubgroup K hP hK hN hNc hG
    (card_sylow_modEq_one p G) ht hc z hz ha (hA z)
  refine Or.inr ⟨by simpa using dvd_add hd' hm', or_iff_not_imp_left.mpr hlo, ?_⟩
  intro hbad
  subst b
  rcases hb with h | ⟨h₂, hv⟩
  · exact z.degreeNat_pos.ne' h
  · have hle := single_le_sum (fun i _ => sq_nonneg (f i)) (mem_univ z)
    exact hv ((ht' h₂ z hz _ ha (hA z)).possible
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans hsum))

end Erdos1160.CharacterRows
