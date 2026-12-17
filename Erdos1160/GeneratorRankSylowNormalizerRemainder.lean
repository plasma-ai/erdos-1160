module

public import Erdos1160.NonsolvableGeneratorRank
public import Erdos1160.ProjectiveProductSocleRemainder
public import Erdos1160.SylowNormalizerSocleRemainder

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The Sylow normalizer census after saving a generator
-/

@[expose] public section

open Equiv Filter Finset

namespace Erdos1160

/-- A proper Sylow normalizer gives a faithful action of a nonabelian simple group. -/
theorem gWith_simple_le_sylow_normalizer_tuples_saved_generator {d p : ℕ} (hp : p ∈ d.primeFactors) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤
      (sylowNormalizerDegree (d / p ^ d.factorization p) p).factorial ^ (d.primeFactorsList.length - 1) := by
  classical
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  refine le_trans ?_ (gWith_of_embeds_perm_rank_le _ d (d.primeFactorsList.length - 1))
  apply Higman.gWith_le_of_order_cover
  intro S hS ⟨hsimple, hnoncomm⟩
  let : IsSimpleGroup S := hsimple
  let P : Sylow p S := default
  let H := Subgroup.normalizer (P : Set S)
  have hproper : H ≠ ⊤ := by
    intro htop
    let : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    have hne := P.ne_bot_of_dvd_card (hS ▸ (Nat.mem_primeFactors.mp hp).2.1)
    have hP := (IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup).resolve_left hne
    have hpg : IsPGroup p (⊤ : Subgroup S) := hP ▸ P.isPGroup'
    exact hnoncomm (Subgroup.center_eq_top_iff.mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)).resolve_left
        (hpg.of_equiv Subgroup.topEquiv).bot_lt_center.ne'))
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hproper (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hPidx : P.index = d / p ^ d.factorization p := by
    rw [P.toSubgroup.index_eq_card_div]
    rw [P.card_eq_multiplicity, hS]
  have hdegree : H.index ≤ sylowNormalizerDegree (d / p ^ d.factorization p) p := by
    rw [← hPidx, ← P.card_eq_index_normalizer]
    apply Finset.le_sup (f := id)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨P.card_dvd_index, Subgroup.index_ne_zero_of_finite⟩,
      card_sylow_modEq_one p S⟩
  let e := (Finite.equivFin (S ⧸ H)).trans (finCongr H.index_eq_card.symm)
  let f := MulAction.toPermHom S (S ⧸ H)
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
  let j := Fin.castLEEmb hdegree
  have hns : ¬ Group.IsSolvable S := fun h => hnoncomm ⟨⟨(IsSimpleGroup.comm_iff_isSolvable.mpr h)⟩⟩
  have hr := rank_add_one_le_primeFactorsList_length_of_nonsolvable S hns
  rw [hS] at hr
  exact ⟨⟨(Perm.viaEmbeddingHom j).comp (e.permCongrHom.toMonoidHom.comp f),
      (Perm.viaEmbeddingHom_injective j).comp (e.permCongrHom.injective.comp hf)⟩,
    by omega⟩

/-- Combine the previous census with all Sylow normalizer tuple counts. -/
def rankSylowNormalizerSimpleCensus (d : ℕ) : ℕ :=
  (insert (sylowNormalizerSimpleCensus d) (d.primeFactors.image fun p =>
    (sylowNormalizerDegree (d / p ^ d.factorization p) p).factorial ^ (d.primeFactorsList.length - 1))).min'
    (insert_nonempty _ _)

theorem gWith_simple_le_rankSylowNormalizerSimpleCensus (d : ℕ) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤ rankSylowNormalizerSimpleCensus d := by
  unfold rankSylowNormalizerSimpleCensus
  apply Finset.le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact gWith_simple_le_sylowNormalizerSimpleCensus d
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact gWith_simple_le_sylow_normalizer_tuples_saved_generator hp

theorem rankSylowNormalizerSimpleCensus_le_normalizer (d : ℕ) :
    rankSylowNormalizerSimpleCensus d ≤ sylowNormalizerSimpleCensus d :=
  Finset.min'_le _ _ (mem_insert_self _ _)

theorem rankSylowNormalizerSimpleCensus_le_sylow {d p : ℕ} (hp : p ∈ d.primeFactors) :
    rankSylowNormalizerSimpleCensus d ≤
      (sylowNormalizerDegree (d / p ^ d.factorization p) p).factorial ^ (d.primeFactorsList.length - 1) :=
  Finset.min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hp))

/-- The saved generator lowers the cost of every Sylow normalizer profile. -/
theorem socleTupleCostWith_rankSylowNormalizer_le_normalizer {k : ℕ} (s : Fin k → ℕ) (d : ℕ) :
    socleTupleCostWith rankSylowNormalizerSimpleCensus s d ≤ socleTupleCostWith sylowNormalizerSimpleCensus s d := by
  unfold socleTupleCostWith
  apply Nat.mul_le_mul_right
  exact Finset.prod_le_prod fun i _ => rankSylowNormalizerSimpleCensus_le_normalizer (s i)

theorem hasLowCostSocleProfile_rankSylowNormalizer_of_normalizer {b : ℕ} {E : FiniteGrp.{0}}
    (h : HasLowCostSocleProfileWith sylowNormalizerSimpleCensus b E) :
    HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus b E := by
  obtain ⟨G, u, hG | ⟨j, s, hcost, hprofile⟩⟩ := h
  · exact ⟨G, u, Or.inl hG⟩
  · exact ⟨G, u, Or.inr ⟨j, s, (socleTupleCostWith_rankSylowNormalizer_le_normalizer _ _).trans hcost, hprofile⟩⟩

/-- At every exponent from 256 the enlarged terminal family costs one part in 256. -/
theorem mul_sum_binary_light_rank_sylow_normalizer_profiles_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn
        (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus (binaryLightSocleBits m))) n) ≤
      g (2 ^ m) := by
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256 hm
    (binaryLightSocleBits_budget hm) _ (hasLowCostSocleProfileWith_mulEquiv_iff _ _)
  intro n hn _ _ _ d hd
  exact gWith_low_cost_radical_free_le_with _ gWith_simple_le_rankSylowNormalizerSimpleCensus _ d
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn)

/-- The normalizer profile and the enlarged projective and product-socle class on binary-light rows. -/
def HasRankNormalizerOrProjectiveOrProductSocleQuotient (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus (binaryLightSocleBits m)) G ∨
    HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle G

theorem mul_sum_binary_light_rank_normalizer_or_projective_or_product_socle_le {m : ℕ} (hm : 256 ≤ m) :
    256 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m,
      gWith (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) n) ≤ 2*g (2^m) := by
  classical
  let A := HasSolvableRadicalQuotientIn
    (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus (binaryLightSocleBits m))
  let B := HasSolvableRadicalQuotientIn HasProjectiveRepresentationOrProductSocle
  let s := (Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m
  have hrow (n : ℕ) : gWith (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) n ≤
      gWith A n + gWith B n := by
    let X : Fin 2 → FiniteGrp.{0} → Prop := ![A, B]
    have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
      (P := HasRankNormalizerOrProjectiveOrProductSocleQuotient m) (by
        rintro G _ (ha | hb)
        · exact ⟨0, ha⟩
        · exact ⟨1, hb⟩)
    simpa [X, Fin.sum_univ_two] using hh
  have hsum := sum_le_sum (s := s) fun n _ => hrow n
  rw [sum_add_distrib] at hsum
  have ha : 256 * (∑ n ∈ s, gWith A n) ≤ g (2^m) := mul_sum_binary_light_rank_sylow_normalizer_profiles_le hm
  have hb : 256 * (∑ n ∈ s, gWith B n) ≤ g (2^m) := mul_sum_binary_light_projective_representation_or_product_socle_le hm
  change 256 * (∑ n ∈ s, gWith (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) n) ≤ 2*g (2^m)
  omega

/-- The remaining 29/256 estimate excludes both counted radical quotient classes
on the binary-light rows. -/
theorem exists_largeOddPartRemainderBound_of_remaining_rank_normalizer_projective_and_product_socle {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLightAt (HasRankNormalizerOrProjectiveOrProductSocleQuotient m) Q m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_light hpower Q _
    ((eventually_ge_atTop 256).mono fun _ hm => mul_sum_binary_light_rank_normalizer_or_projective_or_product_socle_le hm)
    hother

end Erdos1160
