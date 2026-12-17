module

public import Erdos1160.ConstantInvolution
public import Erdos1160.InverterMoments
public import Erdos1160.PrimeCharacterCensus
public import Erdos1160.WeightedFusion
import all Erdos1160.CyclicSylowInverseFusion
import all Erdos1160.InvolutionDegreeRestriction
import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1716ElementCounts
import Erdos1160.PairedPrimeEdgeMoment
import all Erdos1160.PrimeClassSquareCoefficient

/-!
# Involution classes distinct from the inverting class

For a self-centralizing Sylow subgroup of prime order the coefficient
is zero or the prime. In the second case a conjugate of the involution
lies in the normalizer, so the automizer order divides its centralizer order.
-/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local notation "R" => ZMod p

theorem central_moments (hp : 2 < p) (hns : ¬ Group.IsSolvable G)
    (P : Sylow p G) (hP : ∀ Q : Sylow p G, Nat.card Q = p)
    (hC : ∀ Q : Sylow p G, Nat.card (centralizer (Q : Set G)) = p)
    (x : G) (hxP : x ∈ P) (hx : orderOf x = p) (t : G) (ht : orderOf t = 2)
    {m : ℕ} (hm : m ∣ Nat.card (centralizer ({t} : Set G))) :
    ∃ u ∈ (Nat.card G).divisors, p ∣ u ∧ m ∣ Nat.card G / u ∧
      ∃ k ∈ ({0, p} : Finset ℕ), (k ≠ 0 →
        Nat.card (normalizer (P : Set G)) / p ∣ Nat.card G / u) ∧
      (∃ z : G, orderOf z = 2 ∧ Nat.card (ConjClasses.mk z).carrier = u) ∧
      ∃ f : Irr G → ℤ, f Irr.one = 1 ∧
        (∑ χ, f χ ^ 2) = ((Nat.card G / u : ℕ) : ℤ) ∧
        (∀ χ, χ ≠ Irr.one → TraceAtInvolution 1 u χ.degreeNat (f χ)) ∧
        (∀ a : R, a ≠ 0 → ∑ χ, (f χ : ℂ) * χ (x ^ a.val) = 0) ∧
        (∀ a : R, a ≠ 0 →
          ∑ χ, (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) * χ (x ^ a.val) =
            ((k * (Nat.card G / u) ^ 2 : ℕ) : ℂ)) := by
  classical
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have ho : ¬ 2 ∣ p := (Fact.out : p.Prime).odd_of_ne_two (by omega) |>.not_two_dvd_nat
  let u := Nat.card (ConjClasses.mk t).carrier
  let C := Nat.card (centralizer ({t} : Set G))
  have hu : u * C = Nat.card G := ConjClasses.nat_card_carrier_mul_card_centralizer t
  have hu' : 0 < u := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ hu) Nat.card_pos
  have hdiv : Nat.card G / u = C := by rw [← hu, Nat.mul_div_cancel_left C hu']
  have hpu : p ∣ u := by
    have hd : p ∣ u * C := by rw [hu, ← hP P]; exact P.toSubgroup.card_subgroup_dvd_card
    exact ((Fact.out : p.Prime).dvd_mul.mp hd).resolve_right
      (prime_not_dvd_involution_centralizer ho hP hC ht)
  have hg := power_generates P.toSubgroup (hP P) x hxP hx 1 one_ne_zero
  rw [ZMod.val_one, pow_one] at hg
  have he : centralizer (P : Set G) = P.toSubgroup := by
    symm
    apply eq_of_le_of_card_ge _ (by rw [hC, hP])
    rw [← show (zpowers x : Set G) = (P : Set G) from congrArg SetLike.coe hg, ← hg,
      zpowers_eq_closure, centralizer_closure]
    rw [← zpowers_eq_closure]
    exact zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)
  obtain ⟨k, hk, hprod⟩ := constant_involution_coefficient hp P.toSubgroup t ht (hP P) he
  choose f hf using fun χ : Irr G => (involution_character_value hns χ t hsq).imp fun z h => h.1
  refine ⟨u, Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ hu, Nat.card_pos.ne'⟩,
    hpu, hdiv.symm ▸ hm, k, hk, ?_, ⟨t, ht, rfl⟩, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk'
    have hne := (hprod x hg).trans_ne hk'
    rw [MonoidAlgebra.classMulCoeff_eq (z := x) ConjClasses.mem_carrier_mk] at hne
    obtain ⟨⟨⟨a, b⟩, ha, hb, hab⟩⟩ := (Nat.card_ne_zero.mp hne).1
    change a * b = x at hab
    have ha' := inverse_of_class_involution t ht ha
    have hb' := inverse_of_class_involution t ht hb
    have haa : a * a = 1 := by simpa only [ha'] using inv_mul_cancel a
    have hi : MulAut.conj a x = x⁻¹ := by
      change a * x * a⁻¹ = x⁻¹
      rw [← hab, mul_inv_rev, ha', hb', ← mul_assoc a a, haa, one_mul]
    have hmem : a ∈ normalizer (P : Set G) := by
      apply mem_normalizer_iff_map_conj_eq.mpr
      change P.toSubgroup.map (MulAut.conj a).toMonoidHom = P.toSubgroup
      rw [← hg, MonoidHom.map_zpowers]
      change zpowers (MulAut.conj a x) = _
      rw [hi, zpowers_inv]
    have hconj : IsConj t a := (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp ha)).symm
    have ha₂ : orderOf a = 2 := by
      obtain ⟨g, h⟩ := isConj_iff.mp hconj
      rw [← h]
      exact ((MulAut.conj g).orderOf_eq t).trans ht
    let y : normalizer (P : Set G) := ⟨a, hmem⟩
    rw [hdiv, show C = Nat.card (centralizer ({a} : Set G)) from
      card_centralizer_eq_of_isConj hconj]
    exact inverter_centralizer_dvd ho P.toSubgroup (hP P) (hC P) y
      ((orderOf_coe y).symm.trans ha₂) (prime_not_dvd_involution_centralizer ho hP hC ha₂)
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
    have hk' := hprod _ hs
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
    rw [hk'] at h
    rw [hdiv]
    simpa only [hw, map_sum, map_mul, map_intCast, starRingEnd_self_apply, map_pow,
      map_natCast, Nat.cast_mul, Nat.cast_pow, C] using congrArg (starRingEnd ℂ) h

end Erdos1160.CharacterRows
