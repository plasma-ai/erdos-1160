module

public import Erdos1160.SingleSimpleSocleClassBudget
public import Erdos1160.SeedThirteenSimpleAutCatalogue
import all Erdos1160.Order3600RadicalFree
import all Erdos1160.Order1680RadicalFree
import all Erdos1160.Order1440
import all Erdos1160.Order2880RadicalQuotients
import all Erdos1160.Order720SimpleChart
import all Erdos1160.Order720SharedThreeNormalizer
import Erdos1160.Order2880SimpleAutomorphisms
import Mathlib.Tactic.FinCases
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.PiSimpleOuterAutomorphismOrder
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order3600Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160.SeedThirteen

private abbrev A5 := alternatingGroup (Fin 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem socle_cases_7200 (G : FiniteGrp.{0}) (hG : Nat.card G = 7200) (hr : solvableRadical G = ⊥) :
    IsSimpleGroup G ∨ HasRadicalFreeSocleType (Fin 2 → A5) G := by
  classical
  have hbot := order1680_no_solvable_normal_subgroup hr
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hbot
  have ht : ∀ d ∈ socleFactoredDivisors 7200, d ≠ 7200 →
      d ∣ 3600 ∨ d ∣ 2880 ∨ d ∣ 2400 ∨ impossibleProper d := by decide +kernel
  have horder (i : Fin k) : s i = 60 ∨ s i = 360 ∨ s i = 720 ∨ s i = 7200 := by
    obtain ⟨hc, hi, hna⟩ := hF i
    let : IsSimpleGroup (F i) := hi
    have hns : ¬ Group.IsSolvable (F i) := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    have hd := (dvd_prod_of_mem s (mem_univ i)).trans (hG ▸ hprod)
    by_cases he : s i = 7200
    · exact Or.inr (Or.inr (Or.inr he))
    rcases ht _ (socleFactoredDivisors_eq 7200 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) he with h | h | h | h
    · have hh := card_cases_of_simple_dvd_3600 (F i) hns (hc ▸ h)
      rw [hc] at hh
      tauto
    · have hh := card_cases_of_simple_dvd_2880 (F i) hns (hc ▸ h)
      simp only [hc, mem_insert, mem_singleton] at hh
      tauto
    · exact Or.inl (hc.symm.trans (card_eq_sixty_of_simple_dvd_2400 (F i) hns (hc ▸ h)))
    · exact (impossibleProper_sound h (hc ▸ sylowNecessary_of_simple (F i) hns)).elim
  have hs (i : Fin k) : 60 ∣ s i := by rcases horder i with h | h | h | h <;> rw [h] <;> decide
  have hp : 60 ^ k ∣ 7200 := by
    have h := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin k => 60) s (fun i _ => hs i)
    simpa only [prod_const, card_univ, Fintype.card_fin, hG] using h.trans hprod
  have hk : k = 1 ∨ k = 2 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card G ≠ 1) (hz.mp he)
    by_contra! hc
    exact (by decide : ¬ 60 ^ 3 ∣ 7200) ((pow_dvd_pow 60 (by omega : 3 ≤ k)).trans hp)
  rcases hk with rfl | rfl
  · let eS : socle G ≃* F 0 := e.trans (MulEquiv.piUnique _)
    let : IsSimpleGroup (F 0) := (hF 0).2.1
    let : IsSimpleGroup (socle G) := eS.isSimpleGroup
    have hcard : Nat.card (socle G) = s 0 := (Nat.card_congr eS.toEquiv).trans (hF 0).1
    have hd := Subgroup.card_dvd_of_injective (MulAut.conjNormal (H := socle G))
      (socle_conjugation_injective_of_radical_free hbot)
    rw [hG] at hd
    rcases horder 0 with h | h | h | h
    · exact ((by decide : ¬ 7200 ∣ 720) (hd.trans (card_mulAut_dvd_720_of_simple_sixty (hcard.trans h)))).elim
    · have he : Nat.card (FiniteGrp.of (socle G)) = 360 := hcard.trans h
      have ha := @simpleAutMultiple_dvd_bound (FiniteGrp.of (socle G)) (show IsSimpleGroup (socle G) from inferInstance) (by rw [he]; decide)
      rw [he] at ha
      exact ((by decide : ¬ 7200 ∣ 4320) (hd.trans ha)).elim
    · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have he := hcard.trans h
      have ha := card_mulAut_dvd_4320_of_ten_sylow_three (simple_order720_card_sylow_three he)
        (fun P => (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 80) he (by decide)).1)
        (fun hx hp hq => simple_order720_sylow_three_ti he hx hp hq)
      exact ((by decide : ¬ 7200 ∣ 4320) (hd.trans ha)).elim
    · have htop := (socle G).eq_top_of_card_eq ((hcard.trans h).trans hG.symm)
      let w : G ≃* F 0 := ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).symm.trans eS
      exact Or.inl w.isSimpleGroup
  · have hd : s 0 * s 1 ∣ 7200 := by simpa only [Fin.prod_univ_two, hG] using hprod
    have hsi : s 0 = 60 ∧ s 1 = 60 := by
      rcases horder 0 with h | h | h | h <;> rcases horder 1 with h' | h' | h' | h' <;>
        rw [h, h'] at hd <;> first | exact ⟨h, h'⟩ | norm_num at hd
    have hf (i : Fin 2) : Nat.card (F i) = 60 := by
      rw [(hF i).1]
      fin_cases i
      · exact hsi.1
      · exact hsi.2
    let : ∀ i, IsSimpleGroup (F i) := fun i => (hF i).2.1
    let u (i : Fin 2) := (mulEquiv_alternating_five_of_simple_sixty (hf i)).some
    exact Or.inr ⟨hbot, ⟨e.trans (MulEquiv.piCongrRight u)⟩⟩

/-- The only nonsimple radical-free socle is a pair of alternating groups on five letters.
The ambient group chooses a subgroup of order two in the outer group of order at most eight. -/
theorem radical_free_order7200_le_simple_add : gWith (fun G => solvableRadical G = ⊥) 7200 ≤
    gWith (fun G => IsSimpleGroup G) 7200 + 8 := by
  classical
  let : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hA : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    decide
  have hna : ¬ IsMulCommutative A5 := by
    intro h
    let : IsMulCommutative A5 := h
    have hp : (Nat.card A5).Prime := IsSimpleGroup.prime_card
    rw [hA] at hp
    exact (by decide : ¬ Nat.Prime 60) hp
  have hz : center A5 = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
    (fun he => hna (center_eq_top_iff.mp he))
  have he : Nat.card (FiniteGrp.of A5) = 60 := hA
  have ha := @simpleAutMultiple_dvd_bound (FiniteGrp.of A5) (show IsSimpleGroup A5 from inferInstance) (by rw [he]; decide)
  rw [he] at ha
  have hle : Nat.card (MulAut A5) ≤ 120 := Nat.le_of_dvd (by decide) ha
  rw [card_mulAut_eq_card_outer_mul_card hz, hA] at hle
  have ho : Nat.card (OuterAutomorphismGroup A5) ≤ 2 := by omega
  have hprod := card_outer_pi_dvd_prod_mul_factorial (fun _ : Fin 2 => A5) (fun _ => hna)
  rw [Fin.prod_univ_two, Nat.card_fin] at hprod
  have h8 : Nat.card (OuterAutomorphismGroup (Fin 2 → A5)) ≤ 8 :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) (Nat.factorial_pos _)) hprod).trans
      ((Nat.mul_le_mul_right (Nat.factorial 2) (Nat.mul_le_mul ho ho)).trans_eq (by decide))
  let Q := HasRadicalFreeSocleType (Fin 2 → A5)
  have hQ : gWith Q 7200 ≤ 8 := by
    have h := gWith_radical_free_of_socle_le_outer_prime_factor_tuples (Fin 2 → A5) 7200
    rw [Nat.card_fun, Nat.card_fin, hA, show (7200 / 60 ^ 2 : ℕ).primeFactorsList.length = 1 by decide +kernel,
      pow_one] at h
    exact h.trans h8
  have hcov : classesWith (fun G => solvableRadical G = ⊥) 7200 ⊆
      classesWith (fun G => IsSimpleGroup G) 7200 ∪ classesWith Q 7200 := by
    rintro _ ⟨G, ⟨hG, hR⟩, rfl⟩
    rcases socle_cases_7200 G hG hR with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  exact (Set.ncard_le_ncard hcov ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hQ _))

end Erdos1160.SeedThirteen
