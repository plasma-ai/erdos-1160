module

public import Erdos1160.Order8064Generation
public import Erdos1160.PrimeOrderPermutationInventory

public section

open Equiv Subgroup

namespace Erdos1160

theorem gWith_order8064_simple_le :
    gWith (fun G => IsSimpleGroup G) 8064 ≤ 3800997510231307918694400 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let S := classesWith (fun G => IsSimpleGroup G) 8064
  change S.ncard ≤ _
  by_cases hn : S.Nonempty
  · obtain ⟨_, G₀, ⟨hg, hi⟩, rfl⟩ := hn
    let : IsSimpleGroup G₀ := hi
    obtain ⟨f, hf, htype⟩ := Order8064.exists_action hg
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G₀) 7 (by rw [hg]; decide)
    let s := f z
    have hs : orderOf s = 7 := (orderOf_injective f hf z).trans hz
    have hcycle := htype z hz
    let C := zpowers s
    let N := normalizer (C : Set Order8064.Ambient)
    let X := {x : Order8064.Ambient // orderOf x = 7}
    let T := Sylow 3 N × N × X
    let model (v : T) := cls (FiniteGrp.of ↥(((C ⊔ v.1.toSubgroup.map N.subtype) ⊔
      zpowers (v.2.1 : Order8064.Ambient)) ⊔ zpowers v.2.2.val))
    have hsub : S ⊆ Set.range model := by
      rintro _ ⟨G, ⟨hG, hiG⟩, rfl⟩
      let : IsSimpleGroup G := hiG
      obtain ⟨Y, t, x, hx, he⟩ := Order8064.exists_model hG s hs hcycle
      exact ⟨(Y, t, ⟨x, hx⟩), ((cls_eq_iff G _).mpr he).symm⟩
    have hN : Nat.card N ≤ 12348 := Nat.le_of_dvd (by decide) (Order8064.normalizer_bounds s hs hcycle).1
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let Y : Sylow 3 N := default
    have hY : Nat.card (Sylow 3 N) ≤ 12348 := (Nat.le_of_dvd Nat.card_pos
      (Y.card_dvd_index.trans Y.toSubgroup.index_dvd_card)).trans hN
    have hX : Nat.card X ≤ 24928970490633600 := by
      have h := card_prime_order_permutations_le_type_sum (d := 21) (by decide : Nat.Prime 7)
      simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
      exact h.trans (by decide +kernel)
    calc
      S.ncard ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
      _ ≤ Nat.card T := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ ≤ 12348 * (12348 * 24928970490633600) := by
        change Nat.card (Sylow 3 N × N × X) ≤ _
        rw [Nat.card_prod, Nat.card_prod]
        exact Nat.mul_le_mul hY (Nat.mul_le_mul hN hX)
      _ = _ := by decide
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.gWith_order8064_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order8064_simple_le
