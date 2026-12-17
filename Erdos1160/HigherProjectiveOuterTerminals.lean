module

public import Erdos1160.HigherProjectiveSpecialLinearTail
public import Erdos1160.CollectiveSocleBalance
import all Erdos1160.FixedSocleOuterCount
import all Erdos1160.PrimeCubeQuotientCover
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.HighSocleExcessTail
import all Erdos1160.ChiefFactorLogBound
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # A census for two-generator outer extensions of projective special linear socles -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The rank restriction concerns the actual quotient by the socle. -/
def HasRankTwoProjectiveSocleModel (r q : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ H : FiniteGrp.{0}, Nonempty (D ≃* H) ∧
    (∀ N : Subgroup H, N.Normal → Group.IsSolvable N → N = ⊥) ∧
    IsProjectiveSpecialLinearModel r q (FiniteGrp.of (socle H)) ∧ Group.rank (H ⧸ socle H) ≤ 2

/-- The socle can have any dimension over any finite field. -/
def HasHigherProjectiveSocleWithRankTwoQuotient (D : FiniteGrp.{0}) : Prop :=
  ∃ r q, 3 ≤ r ∧ 2 ≤ q ∧ HasRankTwoProjectiveSocleModel r q D

theorem hasHigherProjectiveSocleWithRankTwoQuotient_mulEquiv_iff (D E : FiniteGrp.{0}) (e : D ≃* E) :
    HasHigherProjectiveSocleWithRankTwoQuotient D ↔ HasHigherProjectiveSocleWithRankTwoQuotient E := by
  constructor
  · rintro ⟨r, q, hr, hq, H, ⟨u⟩, hH⟩
    exact ⟨r, q, hr, hq, H, ⟨e.symm.trans u⟩, hH⟩
  · rintro ⟨r, q, hr, hq, H, ⟨u⟩, hH⟩
    exact ⟨r, q, hr, hq, H, ⟨e.trans u⟩, hH⟩

private theorem gWith_rankTwoProjectiveSocleModel_le {r q d : ℕ} (hd : 1 < d) (hq : 0 < q) :
    gWith (HasRankTwoProjectiveSocleModel r q) d ≤ (d ^ (d.primeFactorsList.length - 1)) ^ 2 := by
  classical
  by_cases h : (classesWith (HasRankTwoProjectiveSocleModel r q) d).Nonempty
  · obtain ⟨_, D, ⟨hD, H, ⟨u⟩, hrad, hmodel, _⟩, rfl⟩ := h
    let S := socle H
    have hHd := (Nat.card_congr u.toEquiv).symm.trans hD
    have hdiv : Nat.card S ∣ d := hHd ▸ S.card_subgroup_dvd_card
    have hΩ : Group.rank S ≤ d.primeFactorsList.length :=
      (rank_le_prime_factor_length S).trans (Nat.primeFactorsList_sublist_of_dvd hdiv (by omega)).length_le
    have hlen : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr hd)
    have hout := card_outer_le_pow_of_rank_succ (center_eq_bot_of_normal_of_radical_free hrad S)
      (by omega : Group.rank S ≤ d.primeFactorsList.length - 1 + 1)
    let model (t : Fin 2 → OuterAutomorphismGroup S) :=
      cls (FiniteGrp.of ((Subgroup.closure (Set.range t)).comap (outerAutomorphismProjection S)))
    have hcover : classesWith (HasRankTwoProjectiveSocleModel r q) d ⊆ Set.range model := by
      rintro _ ⟨D', ⟨_, H', ⟨v⟩, hrad', hm', hr'⟩, rfl⟩
      obtain ⟨e⟩ := projectiveSpecialLinearModel_mulEquiv_of_parameters hq hm' hmodel
      let uS : socle H' ≃* S := e
      obtain ⟨U, ⟨eH⟩, ⟨eU⟩⟩ := exists_outer_subgroup_model_of_socle hrad' uS
      obtain ⟨t, ht⟩ := exists_tuple_subgroup_of_rank_le U ((Group.rank_congr eU).symm.le.trans hr')
      refine ⟨t, ?_⟩
      dsimp only [model]
      rw [ht]
      exact ((cls_eq_iff D' _).mpr ⟨v.trans eH⟩).symm
    calc
      _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
      _ ≤ Nat.card (Fin 2 → OuterAutomorphismGroup S) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ = Nat.card (OuterAutomorphismGroup S) ^ 2 := by rw [Nat.card_fun, Nat.card_fin]
      _ ≤ _ := Nat.pow_le_pow_left (hout.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hdiv) _)) 2
  · change (classesWith _ d).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty]
    exact Nat.zero_le _

/-- Each field and dimension costs one coordinate. Two outer generators cost at most the
remaining coordinates because inner automorphisms have the full order of the socle. -/
theorem gWith_higherProjectiveSocleWithRankTwoQuotient_le {d : ℕ} (hd : 0 < d) :
    gWith HasHigherProjectiveSocleWithRankTwoQuotient d ≤ d ^ (2 * d.primeFactorsList.length) := by
  classical
  by_cases h1 : d = 1
  · subst d
    have hle : gWith HasHigherProjectiveSocleWithRankTwoQuotient 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite 1)
    simpa only [one_pow, g_one] using hle
  have hlen : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
  let P (i : Fin d × Fin d) := HasRankTwoProjectiveSocleModel (i.1.val + 1) (i.2.val + 1)
  calc
    _ ≤ ∑ i, gWith (P i) d := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D hD ⟨r, q, hr, hq, H, ⟨u⟩, hrad, hm, hk⟩
      obtain ⟨K, f, hK, ⟨e⟩⟩ := hm
      let : Field K := f
      let : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by omega)).2
      have hsd : Nat.card (socle H) ≤ d :=
        Nat.le_of_dvd hd (((Nat.card_congr u.toEquiv).symm.trans hD) ▸ (socle H).card_subgroup_dvd_card)
      obtain ⟨hrs, hqs⟩ := projectiveSpecialLinear_parameters_le_card r (by omega) K
      rw [Nat.card_congr e.toEquiv] at hrs hqs
      rw [hK] at hqs
      change r ≤ Nat.card (socle H) at hrs
      change q ≤ Nat.card (socle H) at hqs
      let i : Fin d × Fin d := (⟨r - 1, by omega⟩, ⟨q - 1, by omega⟩)
      refine ⟨i, H, ⟨u⟩, hrad, ?_, hk⟩
      change IsProjectiveSpecialLinearModel (r - 1 + 1) (q - 1 + 1) (FiniteGrp.of (socle H))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_add_cancel (by omega : 1 ≤ q)]
      exact ⟨K, f, hK, ⟨e⟩⟩
    _ ≤ ∑ _ : Fin d × Fin d, (d ^ (d.primeFactorsList.length - 1)) ^ 2 := by
      apply sum_le_sum
      exact fun _ _ => gWith_rankTwoProjectiveSocleModel_le (by omega) (Nat.succ_pos _)
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      change (d * d) * (d ^ (d.primeFactorsList.length - 1)) ^ 2 = _
      rw [← pow_two, ← pow_mul, ← pow_add]
      congr 1
      omega

/-- Arbitrary solvable-radical extensions preserve the chief-factor bound. -/
theorem gWith_higherProjectiveSocleWithRankTwoQuotient_radical_quotient_le (n : ℕ) (hn : 0 < n) :
    gWith (HasSolvableRadicalQuotientIn HasHigherProjectiveSocleWithRankTwoQuotient) n ≤ n * chiefFactorEnvelope n := by
  have hroot (d : ℕ) (hd : 0 < d) :
      gWith (fun E => solvableRadical E = ⊥ ∧ HasHigherProjectiveSocleWithRankTwoQuotient E) d ≤
        2 ^ 0 * chiefFactorEnvelope d := by
    rw [pow_zero, one_mul]
    exact (Higman.gWith_le_of_order_cover fun _ _ h => h.2).trans ((gWith_higherProjectiveSocleWithRankTwoQuotient_le hd).trans
      (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d)))
  simpa only [pow_zero, one_mul] using
    gWith_radical_quotient_le_with_terminal_excess _ hasHigherProjectiveSocleWithRankTwoQuotient_mulEquiv_iff 0 hroot n hn

/-- The outer quotient can have arbitrary order throughout the binary-light range. -/
theorem mul_sum_binary_light_higherProjectiveSocleWithRankTwoQuotient_le {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn HasHigherProjectiveSocleWithRankTwoQuotient) n) ≤ g (2 ^ m) :=
  mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm _ fun n hn _ _ _ =>
    gWith_higherProjectiveSocleWithRankTwoQuotient_radical_quotient_le n hn

/-- Binary balance of the actual outer quotient suffices for the full terminal group. -/
theorem binaryPartAtMostOddSquare_of_projective_socle_of_outer_balance (D : FiniteGrp.{0})
    (h : IsHigherProjectiveSpecialLinearType (FiniteGrp.of (socle D)))
    (ht : BinaryPartAtMostOddSquare (Nat.card (D ⧸ socle D))) : BinaryPartAtMostOddSquare (Nat.card D) := by
  obtain ⟨r, q, hr, hq, K, f, hK, ⟨u⟩⟩ := h
  let : Field K := f
  let : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by omega)).2
  have hs := binaryPartAtMostOddSquare_projectiveSpecialLinear r hr K
  rw [Nat.card_congr u.toEquiv] at hs
  rw [(socle D).card_eq_card_quotient_mul_card_subgroup]
  exact ht.mul hs

/-- The projective socle count applies to every high row with the existing binary core bound. -/
theorem mul_sum_high_higherProjectiveSocleWithRankTwoQuotient_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSmallCoreWithRadicalQuotientIn HasHigherProjectiveSocleWithRankTwoQuotient n) n) ≤ g (2 ^ m) := by
  apply mul_sum_high_socle_excess_le (fun _ => HasHigherProjectiveSocleWithRankTwoQuotient)
    (fun _ => hasHigherProjectiveSocleWithRankTwoQuotient_mulEquiv_iff) _ hpower hM hbudget
  intro b d hd
  have h := (Higman.gWith_le_of_order_cover (P := fun D => solvableRadical D = ⊥ ∧ HasHigherProjectiveSocleWithRankTwoQuotient D)
    (Q := HasHigherProjectiveSocleWithRankTwoQuotient) (n := d) fun _ _ hg => hg.2).trans
      (gWith_higherProjectiveSocleWithRankTwoQuotient_le hd)
  exact (h.trans (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d))).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b))

end Erdos1160
