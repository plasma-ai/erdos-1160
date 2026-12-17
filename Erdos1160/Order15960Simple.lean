module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Subgroup.Simple
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.Order1680SimpleNormalizers
import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.CyclicSylowInverseFusion

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.SeedFourteen

private theorem card_fixedBy_sylow_eq_card_sylow_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) {t : G}
    (hP : P.toSubgroup ≤ centralizer ({t} : Set G))
    (hall : ∀ Q : Sylow p G, t • Q = Q → Q.toSubgroup ≤ centralizer ({t} : Set G)) :
    Nat.card (fixedBy (Sylow p G) t) = Nat.card (Sylow p (centralizer ({t} : Set G))) := by
  let C := centralizer ({t} : Set G)
  let f (Q : fixedBy (Sylow p G) t) : Sylow p C := Q.val.subtype (hall Q.val (mem_fixedBy.mp Q.property))
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro Q R h
    exact Subtype.ext (Sylow.subtype_injective h)
  · intro R
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq C (P.subtype hP) R
    have hle := Sylow.smul_le hP g
    have ht : t ∈ centralizer (((g • P : Sylow p G) : Subgroup G) : Set G) :=
      mem_centralizer_iff.mpr fun x hx => mem_centralizer_singleton_iff.mp (hle hx)
    have hfix : t • (g • P) = g • P := Sylow.smul_eq_iff_mem_normalizer.mpr
      (centralizer_le_normalizer _ ht)
    exact ⟨⟨g • P, mem_fixedBy.mpr hfix⟩, (Sylow.smul_subtype hP g).symm.trans hg⟩

set_option maxRecDepth 8192 in
private theorem false_of_order15960_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 15960) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 19 G := default
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 3 (by decide : 2 < 15960) hG
    (by decide : 15960 = 19 * 840) (by decide) hns P
  have ht : ∀ r ∈ (840 : ℕ).divisors, primeSylowIncidenceConditions 3 15960 19 r →
      r = 210 := by decide +kernel
  have hS := ht _ hr hcond
  rw [hS] at hN
  change Nat.card (normalizer (P : Set G)) = 76 at hN
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  change Nat.card (centralizer (P : Set G)) * Nat.card f.range = _ at hprod
  rw [hN] at hprod
  change Nat.card f.range ∣ 18 at hd
  change 1 < Nat.card f.range at hlt
  have hd76 : Nat.card f.range ∣ 76 := hprod ▸ dvd_mul_left _ _
  have hd2 : Nat.card f.range ∣ 2 := Nat.dvd_gcd hd76 hd
  have hrange : Nat.card f.range = 2 := by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  rw [hrange] at hprod
  have h38 : Nat.card (centralizer (P : Set G)) = 38 := by omega
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 2
    (h38.symm ▸ (by decide : 2 ∣ 38))
  let t : G := z
  have ht2 : orderOf t = 2 := (Subgroup.orderOf_coe z).trans hz
  have hsq : t ^ 2 = 1 := ht2 ▸ pow_orderOf_eq_one t
  let X := Sylow 19 G
  let : Fintype X := Fintype.ofFinite X
  let a := MulAction.toPermHom G X
  have hpow : (a t) ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  have hsign := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) a t
  have h4 : Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (a t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using card_fixedPoints_modEq_four_of_sign_eq_one (a t) hpow hsign
  change Nat.card (fixedBy X t) % 4 = Nat.card X % 4 at h4
  rw [hS] at h4
  have h19 := card_fixedBy_sylow_modEq_one_of_centralizes P hP z.property
  change Nat.card (fixedBy X t) % 19 = 1 % 19 at h19
  have hQ (Q : Sylow 19 G) : Nat.card Q = 19 :=
    (actual_incidence_conditions 3 (by decide : 2 < 15960) hG
      (by decide : 15960 = 19 * 840) (by decide) hns Q).1
  by_cases hinv : ∃ Q : Sylow 19 G, InvertsSubgroup t Q
  · obtain ⟨Q, hQinv⟩ := hinv
    have hle := card_fixedBy_sylow_le_of_inverts Q (hQ Q) (by decide) hQinv
    rw [hS] at hle
    change Nat.card (fixedBy X t) ≤ 12 at hle
    omega
  let C := centralizer ({t} : Set G)
  have hPC : P.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
    (mem_centralizer_iff.mp z.property x hx)
  have he := card_fixedBy_sylow_eq_card_sylow_centralizer P hPC (fun Q hfix => by
    have hc := (involution_centralizes_or_inverts_prime_subgroup Q.toSubgroup (hQ Q) hsq
      (Sylow.smul_eq_iff_mem_normalizer.mp hfix)).resolve_right (fun hi => hinv ⟨Q, hi⟩)
    exact fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hc x hx))
  let Q := P.subtype hPC
  have hQc : Nat.card Q = 19 := (Nat.card_congr (subgroupOfEquivOfLe hPC).toEquiv).trans hP
  have hmul := Q.toSubgroup.card_mul_index
  have htot := C.card_mul_index
  rw [hQc] at hmul
  rw [← hmul, hG, mul_assoc] at htot
  have h840 : Q.index * C.index = 840 := by omega
  have hdvd := Q.card_dvd_index.trans (show Q.index ∣ 840 from ⟨C.index, h840.symm⟩)
  have hcases : ∀ d ∈ (840 : ℕ).divisors, d ≡ 1 [MOD 19] → d = 1 ∨ d = 20 ∨ d = 210 := by
    decide +kernel
  have hchoice := hcases _ (Nat.mem_divisors.mpr ⟨hdvd, by decide⟩) (card_sylow_modEq_one 19 C)
  have hne : t ≠ 1 := by intro h; simp [h] at ht2
  have hless := order1040_simple_fixedBy_sylow_lt hne (hS.symm ▸ (by decide : 1 < 210))
  rw [hS] at hless
  change Nat.card (fixedBy X t) < 210 at hless
  change Nat.card (fixedBy X t) = Nat.card (Sylow 19 C) at he
  omega

/-- A simple group cannot have order 15960. -/
theorem gWith_order15960_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 15960 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 15960 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hs⟩
    let : IsSimpleGroup G := hs
    apply false_of_order15960_simple G hG
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hd := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 15960))
    rw [hG] at hd
    omega
  simp [gWith, he]

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order15960_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order15960_simple_eq_zero
