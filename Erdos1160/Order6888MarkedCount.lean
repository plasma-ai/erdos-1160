module

public import Erdos1160.PrimeCycleNormalizer
public import Erdos1160.Classes

public section

open Equiv Subgroup

namespace Erdos1160

theorem order6888_marked_normalizer_le (y : Perm (Fin 42))
    (hy : y.cycleType = Multiset.replicate 10 4) :
    Nat.card (normalizer (zpowers y : Set (Perm (Fin 42)))) ≤ 15220290355200 := by
  let Y := zpowers y
  have hc : Nat.card (centralizer ({y} : Set (Perm (Fin 42)))) = 7610145177600 := by
    rw [Perm.nat_card_centralizer, hy, Fintype.card_fin]
    decide +kernel
  have hord : orderOf y = 4 := by rw [← y.lcm_cycleType, hy]; decide
  have hY : Nat.card Y = 4 := (Nat.card_zpowers y).trans hord
  let f := Y.normalizerMonoidHom
  have hk : Nat.card f.ker ≤ 7610145177600 := by
    change Nat.card Y.normalizerMonoidHom.ker ≤ _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (Y : Set (Perm (Fin 42))))).toEquiv]
    exact (Subgroup.card_le_of_le (centralizer_le (Set.singleton_subset_iff.mpr (mem_zpowers y)))).trans_eq hc
  have ha : Nat.card (MulAut Y) = 2 := by rw [IsCyclic.card_mulAut, hY]; decide
  have hr : Nat.card f.range ≤ 2 := (Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective).trans_eq ha
  rw [← Subgroup.card_ker_mul_card_range f]
  exact (Nat.mul_le_mul hk hr).trans_eq (by decide)

theorem order6888_simple_count_of_marked_cover (c : Perm (Fin 42))
    (hc : orderOf c = 41)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 6888 → IsSimpleGroup G →
      ∃ y ∈ normalizer (zpowers c : Set (Perm (Fin 42))), y.cycleType = Multiset.replicate 10 4 ∧
      ∃ t ∈ normalizer (zpowers y : Set (Perm (Fin 42))), Nonempty (G ≃* ↥(zpowers c ⊔ zpowers t))) :
    gWith (fun G => IsSimpleGroup G) 6888 ≤ 24961276182528000 := by
  classical
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  let N := normalizer (zpowers c : Set (Perm (Fin 42)))
  let Y := {y : N // (y.val : Perm (Fin 42)).cycleType = Multiset.replicate 10 4}
  let T (y : Y) := normalizer (zpowers (y.val.val : Perm (Fin 42)) : Set (Perm (Fin 42)))
  let f (i : Σ y : Y, T y) := cls (FiniteGrp.of ↥(zpowers c ⊔ zpowers i.2.val))
  have hr : classesWith (fun G => IsSimpleGroup G) 6888 ⊆ Set.range f := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    obtain ⟨y, hN, hy, t, ht, h⟩ := hcover G hG hs
    exact ⟨⟨⟨⟨y, hN⟩, hy⟩, ⟨t, ht⟩⟩, ((cls_eq_iff G _).mpr h).symm⟩
  have hY : Nat.card Y ≤ 1640 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (Nat.le_of_dvd (by decide) (card_normalizer_of_prime_cycle_dvd (p := 41) (zpowers c)
        ((Nat.card_zpowers c).trans hc)))
  have hT (y : Y) : Nat.card (T y) ≤ 15220290355200 := order6888_marked_normalizer_le _ y.property
  calc
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hr (Set.finite_range f)
    _ ≤ Nat.card (Σ y : Y, T y) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ y : Y, Nat.card (T y) := Nat.card_sigma
    _ ≤ ∑ _ : Y, 15220290355200 := Finset.sum_le_sum fun y _ => hT y
    _ = Nat.card Y * 15220290355200 := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := (Nat.mul_le_mul_right _ hY).trans_eq (by decide)

end Erdos1160
