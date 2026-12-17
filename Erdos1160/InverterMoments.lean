module

public import Erdos1160.InverterCentralizer
public import Erdos1160.PrimeCharacterCensus
public import Erdos1160.WeightedFusion
import Erdos1160.ClassSquareCentralizerBound
import all Erdos1160.CyclicSylowInverseFusion
import all Erdos1160.InvolutionDegreeRestriction
import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1716ElementCounts
import Erdos1160.PairedPrimeEdgeMoment
import Erdos1160.PrimeClassSquareCoefficient

/-!
# The involution class that inverts a self-centralizing Sylow subgroup

Every nonidentity power of a generator has precisely p factorizations
into two members of this class. The resulting class multiplication
identity is a second weighted sum on the same rows.
-/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local notation "R" => ZMod p

def momentWeight (n d : ℕ) (v : ℤ) : ℤ := (↑(n / d) : ℤ) * v ^ 2

theorem inverter_moments (hp : 2 < p) (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : ∀ Q : Sylow p G, Nat.card Q = p)
    (hC : ∀ Q : Sylow p G, Nat.card (centralizer (Q : Set G)) = p)
    (hN : 2 ∣ Nat.card (normalizer (P : Set G))) (x : G) (hxP : x ∈ P) (hx : orderOf x = p)
    (hcent : ∀ a : R, a ≠ 0 → centralizer ({x ^ a.val} : Set G) = centralizer (P : Set G)) :
    ∃ u ∈ (Nat.card G).divisors, p ∣ u ∧ 2 ∣ Nat.card G / u ∧
      Nat.card (normalizer (P : Set G)) / p ∣ Nat.card G / u ∧
      (Nat.card G / u) ^ 2 ≤ Nat.card G ∧
      (∃ z : G, orderOf z = 2 ∧ Nat.card (ConjClasses.mk z).carrier = u) ∧
      ∃ f : Irr G → ℤ, f Irr.one = 1 ∧
        (∑ χ, f χ ^ 2) = ((Nat.card G / u : ℕ) : ℤ) ∧
        (∀ χ, χ ≠ Irr.one → TraceAtInvolution 1 u χ.degreeNat (f χ)) ∧
        (∀ a : R, a ≠ 0 → ∑ χ, (f χ : ℂ) * χ (x ^ a.val) = 0) ∧
        (∀ a : R, a ≠ 0 →
          ∑ χ, (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) * χ (x ^ a.val) =
            ((p * (Nat.card G / u) ^ 2 : ℕ) : ℂ)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (P : Set G)) 2 hN
  let t : G := y
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe y).trans hy
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have ho : ¬ 2 ∣ p := (Fact.out : p.Prime).odd_of_ne_two (by omega) |>.not_two_dvd_nat
  have hn : t ∉ centralizer (P : Set G) := by
    intro h
    have hd := (centralizer (P : Set G)).orderOf_dvd_natCard h
    rw [ht, hC] at hd
    exact ho hd
  have hi := (involution_centralizes_or_inverts_prime_subgroup P.toSubgroup
    (hP P) hsq y.property).resolve_left hn
  let u := Nat.card (ConjClasses.mk t).carrier
  let C := Nat.card (centralizer ({t} : Set G))
  have hu : u * C = Nat.card G := ConjClasses.nat_card_carrier_mul_card_centralizer t
  have hu' : 0 < u := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ hu) Nat.card_pos
  have hdiv : Nat.card G / u = C := by rw [← hu, Nat.mul_div_cancel_left C hu']
  have hc : 2 ∣ C := by
    rw [← ht]
    exact (centralizer ({t} : Set G)).orderOf_dvd_natCard
      (mem_centralizer_singleton_iff.mpr rfl)
  have hpu : p ∣ u := by
    have hd : p ∣ u * C := by rw [hu, ← hP P]; exact P.toSubgroup.card_subgroup_dvd_card
    exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right
      (prime_not_dvd_involution_centralizer ho hP hC ht)
  choose f hf using fun χ : Irr G => (involution_character_value hns χ t hsq).imp fun z h => h.1
  refine ⟨u, Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ hu, Nat.card_pos.ne'⟩,
    hpu, hdiv.symm ▸ hc, ?_, ?_, ⟨t, ht, rfl⟩, f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdiv]
    exact inverter_centralizer_dvd ho P.toSubgroup (hP P) (hC P) y hy
      (prime_not_dvd_involution_centralizer ho hP hC ht)
  · rw [hdiv]
    apply centralizer_sq_le_of_class_mul_coeff x t
    have hz := hcent 1 one_ne_zero
    rw [ZMod.val_one, pow_one] at hz
    rw [hz, hC]
    apply classMulCoeff_square_eq_prime_of_inverts hp x t hx ht (hi x hxP)
    symm
    exact eq_of_le_of_card_ge (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
      (by rw [hz, hC, Nat.card_zpowers, hx])
  · exact_mod_cast (hf Irr.one).symm.trans (Irr.one_apply _)
  · have h := Irr.second_orthogonality t t
    rw [ite_eq_left (IsConj.refl t)] at h
    simp only [hf, map_intCast, ← sq] at h
    rw [hdiv]
    exact_mod_cast h
  · intro χ hχ
    exact value_of_congruence hns t hsq (fun h => by rw [h, orderOf_one] at ht; omega)
      χ hχ (hf χ) (by simp)
  · intro a ha
    have hdis : ¬ IsConj t (x ^ a.val) := by
      rintro ⟨g, hg⟩
      have hd := orderOf_pow_dvd (x := x) a.val
      rw [← SemiconjBy.orderOf_eq (g : G) hg, ht, hx] at hd
      exact ho hd
    have h := Irr.second_orthogonality t (x ^ a.val)
    rw [ite_eq_right hdis] at h
    simpa only [map_sum, map_mul, hf, map_intCast, starRingEnd_self_apply, map_zero] using
      congrArg (starRingEnd ℂ) h
  · intro a ha
    have hs := power_generates P.toSubgroup (hP P) x hxP hx a ha
    have hord : orderOf (x ^ a.val) = p :=
      (Nat.card_zpowers _).symm.trans (by rw [hs]; exact hP P)
    have he : centralizer ({x ^ a.val} : Set G) = zpowers (x ^ a.val) := by
      symm
      exact eq_of_le_of_card_ge (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
        (by rw [hcent a ha, hC, Nat.card_zpowers, hord])
    have hk := classMulCoeff_square_eq_prime_of_inverts hp _ t hord ht
      (hi _ (P.toSubgroup.pow_mem hxP a.val)) he
    have h := class_square_complex_moment t (x ^ a.val)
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
    rw [hk] at h
    rw [hdiv]
    simpa only [hw, map_sum, map_mul, map_intCast, starRingEnd_self_apply, map_pow,
      map_natCast, Nat.cast_mul, Nat.cast_pow, C] using congrArg (starRingEnd ℂ) h

end Erdos1160.CharacterRows
