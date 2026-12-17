module

public import Erdos1160.CentralComplementInvolution
public import Erdos1160.PrimeFixedDegree

/-!
# Involution traces on characters of the principal row

An involution in the centralizer complement gives the same class size
for every character. The value on it is an integer congruent to the
degree modulo four, and also modulo the Sylow prime when the fixed
dimension is prime to that prime.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.CharacterRows

/-- Necessary conditions for an involution class of size `u`. -/
def InvolutionValue (n p u d : ℕ) : Prop :=
  ∃ j ∈ range (2 * d / p + 1),
    let v := (d : ℤ) - (p : ℤ) * j
    v > -(d : ℤ) ∧ v < d ∧ (4 : ℤ) ∣ (d : ℤ) - v ∧
      (d : ℤ) ∣ (u : ℤ) * v ∧ (u : ℤ) * v ^ 2 ≤ n

instance (n p u d : ℕ) : Decidable (InvolutionValue n p u d) := by
  unfold InvolutionValue
  infer_instance

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

omit [IsSimpleGroup G] in
private theorem integral_central_character (χ : Irr G) (y : G) {v : ℤ} (hv : χ y = (v : ℂ)) :
    (χ.degreeNat : ℤ) ∣ (Nat.card (ConjClasses.mk y).carrier : ℤ) * v := by
  have he : χ (ConjClasses.mk y).out = χ y :=
    χ.toClassFunction.apply_eq_of_isConj
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk y).out_eq)
  refine int_dvd_of_integral_mul χ.degreeNat_pos (χ.isIntegral_omega (ConjClasses.mk y)) ?_
  have hpos : (χ.degreeNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.degreeNat_pos.ne'
  rw [Irr.omega_eq, he, hv, Irr.degreeNat_spec]
  push_cast
  field_simp

omit [IsSimpleGroup G] in
private theorem column_sum_sq (y : G) (f : Irr G → ℤ) (hf : ∀ χ, χ y = (f χ : ℂ)) :
    (Nat.card (ConjClasses.mk y).carrier : ℤ) * (∑ χ, f χ ^ 2) = Nat.card G := by
  classical
  have h := Irr.second_orthogonality y y
  rw [ite_eq_left (IsConj.refl y)] at h
  simp only [hf, map_intCast, ← sq] at h
  have hsum : (∑ z, f z ^ 2) = (Nat.card (centralizer ({y} : Set G)) : ℤ) := by
    exact_mod_cast h
  rw [hsum]
  exact_mod_cast ConjClasses.nat_card_carrier_mul_card_centralizer y

variable {p : ℕ} [Fact p.Prime]

/-- The actual trace has these bounds, congruences and divisibility property. -/
def TraceAtInvolution (p u d : ℕ) (v : ℤ) : Prop :=
  v > -(d : ℤ) ∧ v < d ∧ (4 : ℤ) ∣ (d : ℤ) - v ∧ (p : ℤ) ∣ (d : ℤ) - v ∧
    (d : ℤ) ∣ (u : ℤ) * v

omit [Fact p.Prime] in
private theorem value_of_congruence (hns : ¬ Group.IsSolvable G)
    (y : G) (hy : y ^ 2 = 1) (hne : y ≠ 1)
    (χ : Irr G) (hχ : χ ≠ Irr.one)
    {z : ℤ} (hz : χ y = (z : ℂ)) (hres : (p : ℤ) ∣ z - χ.degreeNat) :
    TraceAtInvolution p (Nat.card (ConjClasses.mk y).carrier) χ.degreeNat z := by
  obtain ⟨v, hv, hm, hlo, hhi⟩ := involution_character_value hns χ y hy
  have he : z = v := by exact_mod_cast hz.symm.trans hv
  subst z
  have hn := nonprincipal_norm_ne_degree hns hχ hne
  rw [hv] at hn
  have hl := lt_of_le_of_ne hlo (fun h => hn (by rw [← h]; simp))
  have hh := lt_of_le_of_ne hhi (fun h => hn (by rw [h]; simp))
  have hdiv : (p : ℤ) ∣ (χ.degreeNat : ℤ) - v := by
    rw [← neg_sub]
    exact dvd_neg.mpr hres
  exact ⟨hl, hh, Int.modEq_iff_dvd.mp hm.symm, hdiv, integral_central_character χ y hv⟩

/-- A nonprincipal trace gives a candidate in the integer search. -/
theorem TraceAtInvolution.possible {d n u : ℕ} {v : ℤ} (h : TraceAtInvolution p u d v)
    (hle : (u : ℤ) * v ^ 2 ≤ n) : InvolutionValue n p u d := by
  obtain ⟨hl, hh, hm, hdiv, hd⟩ := h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨j, hj⟩ := hdiv
  have hjp : 0 ≤ j := nonneg_of_mul_nonneg_right (by omega : 0 ≤ (p : ℤ) * j)
    (by exact_mod_cast hp : (0 : ℤ) < p)
  have hu : j.toNat ≤ 2 * d / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm]
    exact_mod_cast (show (p : ℤ) * j.toNat ≤ 2 * (d : ℤ) by
      rw [Int.toNat_of_nonneg hjp]; omega)
  refine ⟨j.toNat, mem_range.mpr (by omega), ?_⟩
  dsimp only
  rw [Int.toNat_of_nonneg hjp, ← hj, sub_sub_cancel]
  exact ⟨hl, hh, hm, hd, hle⟩

/-- A single involution class restricts all characters with fixed dimension
prime to the Sylow prime. The divisibility condition on the complement
is vacuous when it has odd order. -/
theorem complement_involution_value (hns : ¬ Group.IsSolvable G)
    (P K : Subgroup G) [Fintype K] (hP : Nat.card P = p)
    (hK : K ≤ centralizer (P : Set G))
    (hN : ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    {t r : ℕ} (hNc : Nat.card (normalizer (P : Set G)) = p * t)
    (hG : Nat.card G = p * t * r) (hr : r ≡ 1 [MOD p]) (ht : ¬ p ∣ t)
    (hc : ¬ p ∣ Nat.card K) :
    ∃ u ∈ (Nat.card G).divisors, ∃ f : Irr G → ℤ,
      (u : ℤ) * (∑ χ, f χ ^ 2) ≤ Nat.card G ∧
      (2 ∣ Nat.card K → ∀ a : ℕ, 2 ^ a ∣ Nat.card (normalizer (P : Set G)) →
        2 ^ a * u ∣ Nat.card G) ∧
      (2 ∣ Nat.card K → ∀ χ : Irr G, χ ≠ Irr.one →
        ∀ a : ℕ, ¬ p ∣ a → ∑ k : K, χ k.val = (Nat.card K : ℂ) * a →
          TraceAtInvolution p u χ.degreeNat (f χ)) := by
  classical
  by_cases h₂ : 2 ∣ Nat.card K
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨y, hy, hd⟩ := central_complement_involution K _ hN h₂
    have ho : orderOf y.val = 2 := (Subgroup.orderOf_coe y).trans hy
    have hyp : y.val ^ 2 = 1 := ho ▸ pow_orderOf_eq_one y.val
    have hne : y.val ≠ 1 := fun h => by rw [h, orderOf_one] at ho; contradiction
    choose f hf _ _ _ using fun χ : Irr G => involution_character_value hns χ y.val hyp
    refine ⟨Nat.card (ConjClasses.mk y.val).carrier, Nat.mem_divisors.mpr
      ⟨⟨_, (ConjClasses.nat_card_carrier_mul_card_centralizer y.val).symm⟩,
        Nat.card_pos.ne'⟩, f, (column_sum_sq y.val f hf).le, fun _ => hd, fun _ χ hχ a ha hA => ?_⟩
    apply value_of_congruence hns y.val hyp hne χ hχ (hf χ)
    have h := weighted_trace_congruence P K hP hK hN hNc hG hr ht hc χ ha hA
      (fun _ : Unit => y) (by simpa using (Fact.out : p.Prime).not_dvd_one)
      (v := f χ) (fun _ => 1) (fun _ => isIntegral_one) (b := 1) (by simp) (by simpa using hf χ)
    simpa only [mul_one] using h
  · exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.card_pos.ne'⟩,
      fun _ => 0, by simp, fun h => (h₂ h).elim, fun h => (h₂ h).elim⟩

end Erdos1160.CharacterRows
