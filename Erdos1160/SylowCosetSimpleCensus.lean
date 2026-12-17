module

public import Erdos1160.SocleProfileCount

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Finset.Max

/-!
# Counting nonabelian simple groups by their Sylow coset actions
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The cosets of any Sylow subgroup give a faithful action of a nonabelian simple group. -/
theorem gWith_simple_le_sylow_coset_tuples (d : ℕ) {p : ℕ} (hp : p.Prime) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤
      (d / p ^ d.factorization p).factorial ^ d.primeFactorsList.length := by
  let : Fact p.Prime := ⟨hp⟩
  refine le_trans ?_ (gWith_of_embeds_perm_rank_le _ d d.primeFactorsList.length)
  apply Higman.gWith_le_of_order_cover
  intro S hS ⟨hsimple, hnoncomm⟩
  let : IsSimpleGroup S := hsimple
  let P : Sylow p S := default
  let H := P.toSubgroup
  have hproper : H ≠ ⊤ := by
    intro htop
    have hpg : IsPGroup p (⊤ : Subgroup S) := htop ▸ P.isPGroup'
    have hgroup := hpg.of_equiv Subgroup.topEquiv
    exact hnoncomm (Subgroup.center_eq_top_iff.mp
      ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)).resolve_left
        hgroup.bot_lt_center.ne'))
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hproper (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hindex : H.index = d / p ^ d.factorization p := by
    rw [H.index_eq_card_div]
    change Nat.card S / Nat.card P = _
    rw [P.card_eq_multiplicity, hS]
  let e := (Finite.equivFin (S ⧸ H)).trans (finCongr (H.index_eq_card.symm.trans hindex))
  let f := MulAction.toPermHom S (S ⧸ H)
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
  exact ⟨⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩,
    by simpa only [← hS] using rank_le_prime_factor_length S⟩

/-- Take the least of the regular and Sylow coset tuple counts at this order. -/
def sylowCosetSimpleCensus (d : ℕ) : ℕ :=
  (insert (d.factorial ^ d.primeFactorsList.length)
    (d.primeFactors.image fun p => (d / p ^ d.factorization p).factorial ^ d.primeFactorsList.length)).min'
      (insert_nonempty _ _)

theorem gWith_simple_le_sylowCosetSimpleCensus (d : ℕ) :
    gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) d ≤ sylowCosetSimpleCensus d := by
  unfold sylowCosetSimpleCensus
  apply Finset.le_min'
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact gWith_le_regular_perm_tuples _ _
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact gWith_simple_le_sylow_coset_tuples d (Nat.prime_of_mem_primeFactors hp)

theorem sylowCosetSimpleCensus_le_regular (d : ℕ) :
    sylowCosetSimpleCensus d ≤ d.factorial ^ d.primeFactorsList.length :=
  Finset.min'_le _ _ (mem_insert_self _ _)

theorem sylowCosetSimpleCensus_le_sylow {d p : ℕ} (hp : p ∈ d.primeFactors) :
    sylowCosetSimpleCensus d ≤ (d / p ^ d.factorization p).factorial ^ d.primeFactorsList.length :=
  Finset.min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hp))

/-- At order 1092 the Sylow 13 cosets give degree 84 and five generators suffice. -/
theorem sylowCosetSimpleCensus_1092_le : sylowCosetSimpleCensus 1092 ≤ (84 : ℕ).factorial ^ 5 := by
  have h13 : 13 ∈ (1092 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have hval : (1092 : ℕ).factorization 13 = 1 := by decide +kernel
  have hlen : (1092 : ℕ).primeFactorsList.length = 5 := by decide +kernel
  simpa only [hval, pow_one, show 1092 / 13 = 84 by decide, hlen] using sylowCosetSimpleCensus_le_sylow h13

end Erdos1160
