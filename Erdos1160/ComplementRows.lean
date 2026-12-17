module

public import Erdos1160.ComplementClass
public import Erdos1160.ComplementMoment
public import Erdos1160.FullFusion
public import Erdos1160.FullProjection
public import Erdos1160.ReversingIncidence
import all Erdos1160.InvolutionDegreeRestriction
import all Erdos1160.PrimeDegreeBasics

/-! # Necessary conditions with a nontrivial centralizer complement -/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

def ComplementRows {α : Type} [Fintype α] (d : α → ℕ) (e : α) (n p c : ℕ) : Prop :=
  ∃ u ∈ n.divisors, (2 ∣ c ∨ p ∣ u) ∧ (2 ∣ n / u ∧
    (2 ∣ c → classCompatible p c (n / u))) ∧
    ∃ (v f : α → ℤ), f e = 1 ∧ v e = 1 ∧
      (∑ z, v z ^ 2) = p ∧ (∑ z, f z ^ 2) = ((n / u : ℕ) : ℤ) ∧
      (∑ z, (d z : ℤ) * v z) = 0 ∧ (∑ z, f z * v z) = 0 ∧
      (∃ w : ℕ, p * c * (p - 1) ∣ w ∧ w < p * c * (p - 1) * (n / u) ∧
        (p : ℤ) * c * (∑ z, momentWeight n (d z) (f z) * v z) = (w : ℤ) ^ 2) ∧
      ∀ z, z ≠ e → v z ≠ 0 → (p : ℤ) ∣ (d z : ℤ) - v z ∧ 2 * p ≤ d z ∧
        TraceAtInvolution (if 2 ∣ c then p else 1) u (d z) (f z)

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local notation "R" => ZMod p

theorem complement_rows (hp : 2 < p) (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : Nat.card P = p)
    (K : Subgroup G) [Fintype K] (hK : K ≤ centralizer (P : Set G))
    (hC : Nat.card (centralizer (P : Set G)) = p * Nat.card K) (hc : ¬ p ∣ Nat.card K)
    (hN : ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hfuse : Nat.card (normalizer (P : Set G)) = p * Nat.card K * (p - 1))
    (hlarge : Nat.card K ≠ 1) (y : G) (hy : orderOf y = 2)
    (hyK : 2 ∣ Nat.card K → y ∈ K)
    (hyu : 2 ∣ Nat.card K ∨ p ∣ Nat.card (ConjClasses.mk y).carrier) :
    ComplementRows Irr.degreeNat (Irr.one : Irr G) (Nat.card G) p (Nat.card K) := by
  classical
  obtain ⟨x, hxP, hx, U, hU, h1, hu, hcent, hfus⟩ := prime_sylow_multipliers P hP
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [← hu] at hprod hd hlt
  have hNc : Nat.card (normalizer (P : Set G)) = p * (Nat.card K * U.card) := by
    rw [← hprod, ← mul_assoc, ← hC]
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
  have hfull : U.card = p - 1 := by
    rw [hC, hfuse] at hprod
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Fact.out : p.Prime).pos Nat.card_pos) hprod
  obtain ⟨v, hve, hv, hmod, hw⟩ :=
    full_projection U hU h1 T m Irr.degreeNat Irr.degreeNat_pos hm hcol hid Irr.one he hfull
  let u := Nat.card (ConjClasses.mk y).carrier
  let C := Nat.card (centralizer ({y} : Set G))
  have hu : u * C = Nat.card G := ConjClasses.nat_card_carrier_mul_card_centralizer y
  have hdiv : Nat.card G / u = C :=
    by rw [← hu, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ hu)
      Nat.card_pos)]
  have hyp : y ^ 2 = 1 := hy ▸ pow_orderOf_eq_one y
  have hne : y ≠ 1 := fun h => by rw [h, orderOf_one] at hy; contradiction
  choose f hf _ _ _ using fun χ : Irr G => involution_character_value hns χ y hyp
  have hmoment := complement_moments hp P.toSubgroup K hP hK hC hc x y hxP hx hy f hf
  refine ⟨u, Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ hu, Nat.card_pos.ne'⟩,
    hyu, ?_, v, f, ?_, hve, hv, ?_, hw (fun z => z.degreeNat) 0 ?_, hw f 0 ?_, ?_, ?_⟩
  · rw [hdiv]
    refine ⟨?_, fun h₂ => classCompatible_of_centralizes P y hy (hK (hyK h₂)) hfuse⟩
    rw [← hy]
    exact (centralizer ({y} : Set G)).orderOf_dvd_natCard (mem_centralizer_singleton_iff.mpr rfl)
  · exact_mod_cast (hf Irr.one).symm.trans (Irr.one_apply _)
  · have h := Irr.second_orthogonality y y
    rw [ite_eq_left (IsConj.refl y)] at h
    simp only [hf, map_intCast, ← sq] at h
    rw [hdiv]
    exact_mod_cast h
  · simpa only [Int.cast_natCast, Int.cast_zero] using hid
  · intro a ha
    rw [Int.cast_zero]
    exact (hmoment a ha).1
  · let W := Nat.card (reversingClass P.toSubgroup y) * C
    have hsq := hw (fun z => (p : ℤ) * Nat.card K * momentWeight (Nat.card G) z.degreeNat (f z))
      ((W : ℤ) ^ 2) (fun a ha => by
        rw [Int.cast_pow, Int.cast_natCast]
        exact (hmoment a ha).2)
    have hinc := reversing_incidence P y hne
    dsimp only at hinc
    rw [hfuse] at hinc
    refine ⟨W, hinc.1, by rw [hdiv]; exact hinc.2, ?_⟩
    simpa only [mul_assoc, ← mul_sum] using hsq
  · intro z hz hvz
    have ha : ¬ p ∣ ∑ j, m z j := by
      intro h
      have hvd : (p : ℤ) ∣ v z := by
        simpa only [sub_sub_cancel] using dvd_sub (Int.natCast_dvd_natCast.mpr h) (hmod z)
      have hle := (single_le_sum (fun i _ => sq_nonneg (v i)) (mem_univ z)).trans_eq hv
      obtain ⟨l, hl⟩ := hvd
      have hpos := sq_pos_of_ne_zero (show l ≠ 0 by intro heq; simp [heq] at hl; contradiction)
      rw [hl, mul_pow] at hle
      have h₁ := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ l ^ 2 by omega) (sq_nonneg (p : ℤ))
      nlinarith [show (2 : ℤ) < p by omega]
    obtain ⟨hd', hlo⟩ := fixed_degree_constraints hns P.toSubgroup K hP hK hN hNc hG
      (card_sylow_modEq_one p G) ht hc z hz ha (hA z)
    refine ⟨by simpa using dvd_add hd' (hmod z), hlo hlarge, ?_⟩
    split
    · next h₂ =>
      let a : K := ⟨y, hyK h₂⟩
      apply value_of_congruence hns y hyp hne z hz (hf z)
      have h := weighted_trace_congruence P.toSubgroup K hP hK hN hNc hG
        (card_sylow_modEq_one p G) ht hc z ha (hA z)
        (fun _ : Unit => a) (by simpa using (Fact.out : p.Prime).not_dvd_one)
        (v := f z) (fun _ => 1) (fun _ => isIntegral_one) (b := 1) (by simp)
        (by simpa [a] using hf z)
      simpa only [mul_one] using h
    · exact value_of_congruence hns y hyp hne z hz (hf z) (by simp)

end Erdos1160.CharacterRows
