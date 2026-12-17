module

public import Erdos1160.FortyPointSylowMover
import all Erdos1160.Order4960And6072SimpleCount

public section

open Equiv Subgroup

namespace Erdos1160

private theorem forty_point_mark_exists : ∃ c : Perm (Fin 40), c.cycleType = Multiset.replicate 3 13 :=
  (Perm.exists_with_cycleType_iff (Fin 40)).mpr (by decide)

theorem gWith_order4680_simple_le :
    gWith (fun G => IsSimpleGroup G) 4680 ≤ 319830986772877770815625 := by
  obtain ⟨c, hc⟩ := forty_point_mark_exists
  have h := simple_count_le_fixed_free_involution_type (k := 20) (n := 4680) (by decide) c (by
    intro G hg hs
    obtain ⟨t, ht, _, hf, he⟩ := forty_point_sylow_mover_cover (k := 360)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) c hc G hg (by decide)
    exact ⟨t, ht, hf (by decide), he⟩)
  refine h.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType, Fintype.card_fin]
  decide +kernel

theorem gWith_order6240_simple_le :
    gWith (fun G => IsSimpleGroup G) 6240 ≤ 20575793482388469922471875 := by
  classical
  obtain ⟨c, hc⟩ := forty_point_mark_exists
  let T (k : ℕ) := {t : Perm (Fin 40) // t.cycleType = Multiset.replicate k 2}
  let m (k : ℕ) (t : T k) := cls (FiniteGrp.of ↥(zpowers c ⊔ zpowers t.val))
  let f : T 20 ⊕ T 18 → _ := Sum.elim (m 20) (m 18)
  have hh : classesWith (fun G => IsSimpleGroup G) 6240 ⊆ Set.range f := by
    rintro _ ⟨G, ⟨hg, hs⟩, rfl⟩
    obtain ⟨t, _, ht, _, he⟩ := forty_point_sylow_mover_cover (k := 480)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) c hc G hg (by decide)
    rcases ht with ht | ht
    · exact ⟨Sum.inl ⟨t, ht⟩, ((cls_eq_iff G _).mpr he).symm⟩
    · exact ⟨Sum.inr ⟨t, ht⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have hn := (Set.ncard_le_ncard hh (Set.finite_range f)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)
  refine hn.trans_eq ?_
  rw [Nat.card_sum]
  change Nat.card {t : Perm (Fin 40) // t.cycleType = Multiset.replicate 20 2} +
    Nat.card {t : Perm (Fin 40) // t.cycleType = Multiset.replicate 18 2} = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType, Fintype.card_fin]
  decide +kernel

end Erdos1160
