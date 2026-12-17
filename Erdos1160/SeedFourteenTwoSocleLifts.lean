module

public import Erdos1160.SeedFourteenTwoSocleCases
public import Erdos1160.RestrictedRadicalChiefLift
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.PiSimpleOuterAutomorphismOrder
import Erdos1160.SeedThirteenSimpleAutCatalogue
import Erdos1160.ProperSimpleFactorReduction

public section

open Finset Subgroup Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

private abbrev A5 := alternatingGroup (Fin 5)

private theorem card_a5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
  decide

private theorem card_two_a5 : Nat.card TwoAlternatingFive = 3600 := by
  rw [TwoAlternatingFive, Nat.card_fun, Nat.card_fin, card_a5]
  decide

theorem two_a5_outer_dvd_eight : Nat.card (OuterAutomorphismGroup TwoAlternatingFive) ∣ 8 := by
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
  change Nat.card (MulAut A5) ∣ 120 at ha
  rw [card_mulAut_eq_card_outer_mul_card hz, hA] at ha
  have ho : Nat.card (OuterAutomorphismGroup A5) ∣ 2 := by
    exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 60) ha
  have h := card_outer_pi_dvd_prod_mul_factorial (fun _ : Fin 2 => A5) (fun _ => hna)
  rw [Fin.prod_univ_two, Nat.card_fin] at h
  exact h.trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul ho ho) (dvd_refl 2))

theorem two_a5_order {G : FiniteGrp.{0}} (h : HasRadicalFreeSocleType TwoAlternatingFive G) :
    3600 ∣ Nat.card G ∧ Nat.card G / 3600 ∣ 8 := by
  obtain ⟨hr,⟨e⟩⟩ := h
  obtain ⟨U,_,⟨eU⟩⟩ := exists_outer_subgroup_model_of_socle hr e
  have hc := (Nat.card_congr e.toEquiv).trans card_two_a5
  refine ⟨hc ▸ (socle G).card_subgroup_dvd_card, ?_⟩
  have hU : Nat.card U = Nat.card G / 3600 := by
    rw [← Nat.card_congr eU.toEquiv, ← (socle G).index_eq_card,
      (socle G).index_eq_card_div,hc]
  exact hU ▸ U.card_subgroup_dvd_card.trans two_a5_outer_dvd_eight

private def IsoRepresentative (P : FiniteGrp.{0} → Prop) (G : FiniteGrp.{0}) : Prop :=
  ∃ H : FiniteGrp.{0}, Nonempty (G ≃* H) ∧ P H

private theorem isoRepresentative_iff (P : FiniteGrp.{0} → Prop) (E F : FiniteGrp.{0}) (e : E ≃* F) :
    IsoRepresentative P E ↔ IsoRepresentative P F := by
  constructor
  · rintro ⟨H,⟨f⟩,h⟩
    exact ⟨H,⟨e.symm.trans f⟩,h⟩
  · rintro ⟨H,⟨f⟩,h⟩
    exact ⟨H,⟨e.trans f⟩,h⟩

theorem restricted_radical_lift (P : FiniteGrp.{0} → Prop) (d n fuel : ℕ) (hn : 0 < n)
    (hb : n ≤ 2 ^ fuel * d) :
    gWith (HasSolvableRadicalQuotientOrderIn P d) n ≤
      gWith P d * refinedRadicalChiefLiftMultiplier d fuel n := by
  let I := IsoRepresentative P
  have hcov : gWith (HasSolvableRadicalQuotientOrderIn P d) n ≤
      gWith (HasSolvableRadicalQuotientOrderIn I d) n :=
    Higman.gWith_le_of_order_cover (fun E _ h => ⟨h.1,_,⟨MulEquiv.refl _⟩,h.2⟩)
  have h := gWith_radical_quotient_in_le_chief_lift_multiplier I (isoRepresentative_iff P)
    refinedRadicalChiefActionCount d fuel n (refined_radical_chief_factor_bounds _) hn hb
  rw [gWith_radical_quotient_order_in_self I (isoRepresentative_iff P)] at h
  have hsub : classesWith (fun E => solvableRadical E = ⊥ ∧ I E) d ⊆ classesWith P d := by
    rintro _ ⟨G,⟨hG,_,H,⟨e⟩,hP⟩,rfl⟩
    exact ⟨H,⟨(Nat.card_congr e.toEquiv).symm.trans hG,hP⟩,((cls_eq_iff G H).mpr ⟨e⟩).symm⟩
  exact hcov.trans (h.trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard hsub (classesWith_finite _ _))))

theorem two_a5_radical_lift (d n fuel : ℕ) (hn : 0 < n) (hb : n ≤ 2 ^ fuel * d) :
    gWith (HasSolvableRadicalQuotientOrderIn (HasRadicalFreeSocleType TwoAlternatingFive) d) n ≤
      8 ^ (d / 3600).primeFactorsList.length * refinedRadicalChiefLiftMultiplier d fuel n := by
  have h := gWith_radical_free_of_socle_le_outer_prime_factor_tuples TwoAlternatingFive d
  rw [card_two_a5] at h
  exact (restricted_radical_lift _ d n fuel hn hb).trans (Nat.mul_le_mul_right _
    (h.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by decide) two_a5_outer_dvd_eight) _)))

end Erdos1160.SeedFourteen
