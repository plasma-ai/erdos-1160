module

public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
public import Erdos1160.CentralizingSylowFixedCountScreen
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order2464And3432Solvable
import Erdos1160.Order3648Cosets

@[expose] public section

open Subgroup MulAction Finset

namespace Erdos1160.SeedFourteen.Order10920

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem counts (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10920)
    (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 13 G) = 105 ∧ Nat.card (Sylow 7 G) = 260 ∧
      (Nat.card (Sylow 5 G) = 91 ∨ Nat.card (Sylow 5 G) = 546 ∧ (Nat.card (Sylow 3 G) = 91 ∨ Nat.card (Sylow 3 G) = 910)) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have i3 (P : Sylow 3 G) := actual_incidence_conditions 5 (by decide : 2 < 10920) hG
    (by decide : 10920 = 3 * 3640) (by decide) hns P
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have i5 (P : Sylow 5 G) := actual_incidence_conditions 5 (by decide : 2 < 10920) hG
    (by decide : 10920 = 5 * 2184) (by decide) hns P
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have i7 (P : Sylow 7 G) := actual_incidence_conditions 5 (by decide : 2 < 10920) hG
    (by decide : 10920 = 7 * 1560) (by decide) hns P
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have i13 (P : Sylow 13 G) := actual_incidence_conditions 5 (by decide : 2 < 10920) hG
    (by decide : 10920 = 13 * 840) (by decide) hns P
  have l5_7 := linkedSylowIncidence_of_actual (fun P => (i5 P).1)
    (fun P => (i5 P).2.1) (default : Sylow 7 G) (i7 default).1 (i7 default).2.1
  have l7_5 := linkedSylowIncidence_of_actual (fun P => (i7 P).1)
    (fun P => (i7 P).2.1) (default : Sylow 5 G) (i5 default).1 (i5 default).2.1
  have l3_5 := linkedSylowIncidence_of_actual (fun P => (i3 P).1)
    (fun P => (i3 P).2.1) (default : Sylow 5 G) (i5 default).1 (i5 default).2.1
  have l5_3 := linkedSylowIncidence_of_actual (fun P => (i5 P).1)
    (fun P => (i5 P).2.1) (default : Sylow 3 G) (i3 default).1 (i3 default).2.1
  have l3_7 := linkedSylowIncidence_of_actual (fun P => (i3 P).1)
    (fun P => (i3 P).2.1) (default : Sylow 7 G) (i7 default).1 (i7 default).2.1
  have l7_3 := linkedSylowIncidence_of_actual (fun P => (i7 P).1)
    (fun P => (i7 P).2.1) (default : Sylow 3 G) (i3 default).1 (i3 default).2.1
  have l3_13 := linkedSylowIncidence_of_actual (fun P => (i3 P).1)
    (fun P => (i3 P).2.1) (default : Sylow 13 G) (i13 default).1 (i13 default).2.1
  have l13_3 := linkedSylowIncidence_of_actual (fun P => (i13 P).1)
    (fun P => (i13 P).2.1) (default : Sylow 3 G) (i3 default).1 (i3 default).2.1
  have h13 := (by decide +kernel : ∀ s ∈ (840 : ℕ).divisors,
    primeSylowIncidenceConditions 5 10920 13 s → s = 105) _ (i13 default).2.2.1 (i13 default).2.2.2
  have h57 : ∀ r ∈ (2184 : ℕ).divisors, primeSylowIncidenceConditions 5 10920 5 r →
      ∀ s ∈ (1560 : ℕ).divisors, primeSylowIncidenceConditions 5 10920 7 s →
      linkedSylowIncidence 10920 5 7 r s → linkedSylowIncidence 10920 7 5 s r →
      s = 260 ∧ (r = 91 ∨ r = 546) := by decide +kernel
  obtain ⟨h7,h5⟩ := h57 _ (i5 default).2.2.1 (i5 default).2.2.2 _
    (i7 default).2.2.1 (i7 default).2.2.2 l5_7 l7_5
  refine ⟨h13,h7,h5.imp_right fun h => ⟨h,?_⟩⟩
  rw [h] at l3_5 l5_3
  rw [h7] at l3_7 l7_3
  rw [h13] at l3_13 l13_3
  have ht : ∀ r ∈ (3640 : ℕ).divisors, primeSylowIncidenceConditions 5 10920 3 r →
      linkedSylowIncidence 10920 3 5 r 546 → linkedSylowIncidence 10920 5 3 546 r →
      linkedSylowIncidence 10920 3 7 r 260 → linkedSylowIncidence 10920 7 3 260 r →
      linkedSylowIncidence 10920 3 13 r 105 → linkedSylowIncidence 10920 13 3 105 r → r = 91 ∨ r = 910 := by decide +kernel
  exact ht _ (i3 default).2.2.1 (i3 default).2.2.2 l3_5 l5_3 l3_7 l7_3 l3_13 l13_3

theorem marked_involution (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10920)
    (hns : ¬ Group.IsSolvable G) (h13 : Nat.card (Sylow 13 G) = 105) :
    ∃ t : G, orderOf t = 2 ∧ 13 ∣ Nat.card (centralizer ({t} : Set G)) ∧
      Nat.card (centralizer ({t} : Set G)) ∣ 104 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hi (Q : Sylow 13 G) := actual_incidence_conditions 5 (by decide : 2 < 10920) hG
    (by decide : 10920 = 13 * 840) (by decide) hns Q
  obtain ⟨P,t,ht,hc⟩ := exists_centralizing_involution_of_odd_prime_sylow_count hns (hG ▸ (by decide))
    (fun Q => (hi Q).1) (h13 ▸ (by decide))
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hn : t ≠ 1 := by rintro rfl; simp at ht
  have hlt := order1040_simple_fixedBy_sylow_lt (p := 13) hn (h13 ▸ (by decide))
  have hpmod := card_fixedBy_sylow_modEq_one_of_centralizes P (hi P).1 hc
  have hm := simple_involution_card_fixedBy_modEq_four (X := Sylow 13 G) (hG ▸ (by decide)) hsq
  change Nat.card (fixedBy (Sylow 13 G) t) % 4 = Nat.card (Sylow 13 G) % 4 at hm
  change Nat.card (fixedBy (Sylow 13 G) t) % 13 = 1 % 13 at hpmod
  rw [h13] at hlt hm
  have hf : Nat.card (fixedBy (Sylow 13 G) t) = 1 := by
    by_contra hh
    have h53 : Nat.card (fixedBy (Sylow 13 G) t) = 53 := by omega
    have hall (Q : Sylow 13 G) (hQ : Q ∈ fixedBy (Sylow 13 G) t) : t ∈ centralizer (Q : Set G) := by
      have hN := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ)
      refine (involution_centralizes_or_inverts_prime_subgroup Q.toSubgroup (hi Q).1 hsq hN).resolve_right ?_
      intro he
      have hbad := card_fixedBy_sylow_le_of_inverts Q (hi Q).1 (by decide) he
      rw [h13,h53] at hbad
      omega
    have hd := card_fixedBy_dvd_card_of_centralizes P hc hall
    rw [h53,hG] at hd
    exact (by decide : ¬53 ∣ 10920) hd
  obtain ⟨a,ha⟩ := Nat.card_eq_one_iff_exists.mp hf
  have hPC : P.toSubgroup ≤ centralizer ({t} : Set G) := fun x hx =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hc x hx)
  have hle : centralizer ({t} : Set G) ≤ stabilizer G (a : Sylow 13 G) := by
    intro g hg
    have hga : g • (a : Sylow 13 G) ∈ fixedBy (Sylow 13 G) t := by
      apply mem_fixedBy.mpr
      rw [← mul_smul, ← (mem_centralizer_singleton_iff.mp hg), mul_smul, mem_fixedBy.mp a.property]
    exact mem_stabilizer_iff.mpr (congrArg Subtype.val (ha ⟨_,hga⟩))
  have hd := card_dvd_of_le hle
  rw [a.val.stabilizer_eq_normalizer,(hi a.val).2.1,h13] at hd
  exact ⟨t,ht, (hi P).1 ▸ card_dvd_of_le hPC,hd⟩

theorem no_ninety_one (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 10920)
    {p : ℕ} [Fact p.Prime] (hodd : Odd p) (hmin : 3 ≤ p) (hnot : ¬ p ∣ 104)
    (hP : ∀ Q : Sylow p G, Nat.card Q = p) (hN : ∀ Q : Sylow p G, Nat.card (normalizer (Q : Set G)) = 120)
    (h5 : Nat.card (Sylow p G) = 91)
    {t : G} (ht : orderOf t = 2) (hd13 : 13 ∣ Nat.card (centralizer ({t} : Set G)))
    (hd104 : Nat.card (centralizer ({t} : Set G)) ∣ 104) : False := by
  let P : Sylow p G := default
  have hi5 := card_sylow_fixedBy_mul_normalizer t P
  rw [hN P] at hi5
  have hd : 13 ∣ Nat.card (fixedBy (Sylow p G) t) * 120 := hi5 ▸ dvd_mul_of_dvd_right hd13 _
  have h13 := (Nat.Prime.dvd_mul (by decide : Nat.Prime 13)).mp hd
  have hdiv := h13.resolve_right (by decide)
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hm := simple_involution_card_fixedBy_modEq_four (X := Sylow p G) (hG ▸ (by decide)) hsq
  change Nat.card (fixedBy (Sylow p G) t) % 4 = Nat.card (Sylow p G) % 4 at hm
  rw [h5] at hm
  have hpos : 0 < Nat.card (fixedBy (Sylow p G) t) := by omega
  obtain ⟨⟨Q,hQ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have hn := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ)
  have hnc (hc : t ∈ centralizer (Q : Set G)) : False := by
    have hle : Q.toSubgroup ≤ centralizer ({t} : Set G) := fun x hx =>
      mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hc x hx)
    exact hnot (((hP Q) ▸ card_dvd_of_le hle).trans hd104)
  have hinv := (involution_centralizes_or_inverts_prime_subgroup Q.toSubgroup (hP Q) hsq hn).resolve_left hnc
  have hle := card_fixedBy_sylow_le_of_inverts Q (hP Q) hodd hinv
  rw [h5] at hle
  have hfrac : (91 - 1) / p ≤ 30 := (Nat.div_le_div_left hmin (by decide : 0 < 3))
  omega

end Erdos1160.SeedFourteen.Order10920
