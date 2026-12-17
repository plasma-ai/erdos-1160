module

public import Erdos1160.SylowCosetSimpleCensus

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Ring

/-!
# A simple group census from the Sylow normalizers
-/

@[expose] public section

open Finset Equiv

namespace Erdos1160

/-- The largest possible Sylow count from divisibility and the Sylow congruence. -/
def sylowNormalizerDegree (q p : ℕ) : ℕ :=
  (q.divisors.filter fun t => t ≡ 1 [MOD p]).sup id

/-- The normalizer index divides the Sylow index with complementary divisor congruent to q. -/
theorem sylowNormalizerDegree_le_div_residue (q p : ℕ) :
    sylowNormalizerDegree q p ≤ q / max 1 (q % p) := by
  apply Finset.sup_le
  intro t ht
  obtain ⟨ht, hmod⟩ := mem_filter.mp ht
  obtain ⟨⟨u, hu⟩, hq⟩ := Nat.mem_divisors.mp ht
  have hres : q % p = u % p := by
    simpa only [hu, Nat.ModEq, one_mul] using (hmod.mul_right u : t * u ≡ 1 * u [MOD p])
  have hu0 : 0 < u := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp_all
  apply (Nat.le_div_iff_mul_le (by omega)).2
  rw [hu] at hres ⊢
  exact Nat.mul_le_mul_left t (max_le hu0 ((le_of_eq hres).trans (Nat.mod_le _ _)))

/-- A proper Sylow normalizer gives a faithful action of a nonabelian simple group. -/
theorem gWith_simple_le_sylow_normalizer_tuples {d p : ℕ} (hp : p ∈ d.primeFactors) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤
      (sylowNormalizerDegree (d / p ^ d.factorization p) p).factorial ^ d.primeFactorsList.length := by
  classical
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  refine le_trans ?_ (gWith_of_embeds_perm_rank_le _ d d.primeFactorsList.length)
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
  exact ⟨⟨(Perm.viaEmbeddingHom j).comp (e.permCongrHom.toMonoidHom.comp f),
      (Perm.viaEmbeddingHom_injective j).comp (e.permCongrHom.injective.comp hf)⟩,
    by simpa only [← hS] using rank_le_prime_factor_length S⟩

/-- Combine the previous census with all Sylow normalizer tuple counts. -/
def sylowNormalizerSimpleCensus (d : ℕ) : ℕ :=
  (insert (sylowCosetSimpleCensus d) (d.primeFactors.image fun p =>
    (sylowNormalizerDegree (d / p ^ d.factorization p) p).factorial ^ d.primeFactorsList.length)).min'
    (insert_nonempty _ _)

theorem gWith_simple_le_sylowNormalizerSimpleCensus (d : ℕ) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤ sylowNormalizerSimpleCensus d := by
  unfold sylowNormalizerSimpleCensus
  apply Finset.le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact gWith_simple_le_sylowCosetSimpleCensus d
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact gWith_simple_le_sylow_normalizer_tuples hp

theorem sylowNormalizerSimpleCensus_le_coset (d : ℕ) :
    sylowNormalizerSimpleCensus d ≤ sylowCosetSimpleCensus d :=
  Finset.min'_le _ _ (mem_insert_self _ _)

theorem sylowNormalizerSimpleCensus_le_sylow {d p : ℕ} (hp : p ∈ d.primeFactors) :
    sylowNormalizerSimpleCensus d ≤
      (sylowNormalizerDegree (d / p ^ d.factorization p) p).factorial ^ d.primeFactorsList.length :=
  Finset.min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hp))

/-- At orders p u (p+1) with 0 < u < p, the Sylow p action has degree at most p+1. -/
theorem sylowNormalizerSimpleCensus_prime_mul_adjacent {p u : ℕ} (hp : p.Prime)
    (hu : 0 < u) (hup : u < p) :
    sylowNormalizerSimpleCensus (p * (u * (p+1))) ≤
      (p+1).factorial ^ (p * (u * (p+1))).primeFactorsList.length := by
  let q := u * (p+1)
  have hq : 0 < q := Nat.mul_pos hu (Nat.succ_pos p)
  have hres : q % p = u := by
    change u * (p+1) % p = u
    rw [show u * (p+1) = u + p * u by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hup]
  have hnd : ¬ p ∣ q := fun h => hu.ne' (hres.symm.trans (Nat.mod_eq_zero_of_dvd h))
  have hv : (p*q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne', Finsupp.add_apply, hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have hmem : p ∈ (p*q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p q, (Nat.mul_pos hp.pos hq).ne'⟩
  have hc := sylowNormalizerSimpleCensus_le_sylow hmem
  rw [hv, pow_one, Nat.mul_div_cancel_left _ hp.pos] at hc
  apply hc.trans
  apply Nat.pow_le_pow_left
  apply Nat.factorial_le
  apply (sylowNormalizerDegree_le_div_residue q p).trans
  rw [hres, max_eq_right hu]
  exact (Nat.mul_div_cancel_left _ hu).le

end Erdos1160
