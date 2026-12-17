module

public import Erdos1160.Order32256SimpleModels

public section

open Equiv Subgroup

namespace Erdos1160

theorem gWith_order32256_simple_le :
    gWith (fun G => IsSimpleGroup G) 32256 ≤ 64463582850738093466509490725165465600000000 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let S := classesWith (fun G => IsSimpleGroup G) 32256
  change S.ncard ≤ _
  by_cases hn : S.Nonempty
  · obtain ⟨_, G₀, ⟨hg, hi⟩, rfl⟩ := hn
    let : IsSimpleGroup G₀ := hi
    obtain ⟨f, hf, htype⟩ := Order32256.exists_action hg
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G₀) 7 (by rw [hg]; decide)
    let s := f z
    let N := normalizer (zpowers s : Set Order8064.Ambient)
    have hs : orderOf s = 7 := (orderOf_injective f hf z).trans hz
    have ht := htype z hz
    let T := Order32256.Mark s × Order8064.Ambient × Order8064.Ambient
    let model (v : T) := cls (FiniteGrp.of ↥((Order32256.markGroup s v.1 ⊔ zpowers v.2.1) ⊔ zpowers v.2.2))
    have hsub : S ⊆ Set.range model := by
      rintro _ ⟨G,⟨hG,hiG⟩,rfl⟩
      let : IsSimpleGroup G := hiG
      obtain ⟨b,u,x,he⟩ := Order32256.exists_model hG s hs ht
      exact ⟨(b,u,x),((cls_eq_iff G _).mpr he).symm⟩
    have hN : Nat.card N ≤ 12348 := Nat.le_of_dvd (by decide) (Order8064.normalizer_bounds s hs ht).1
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let Y : Sylow 3 N := default
    have hY : Nat.card (Sylow 3 N) ≤ 12348 := (Nat.le_of_dvd Nat.card_pos
      (Y.card_dvd_index.trans Y.toSubgroup.index_dvd_card)).trans hN
    calc
      S.ncard ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
      _ ≤ Nat.card T := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ ≤ (12348+12348) * ((21 : ℕ).factorial * (21 : ℕ).factorial) := by
        change Nat.card ((Sylow 3 N ⊕ N) × Order8064.Ambient × Order8064.Ambient) ≤ _
        rw [Nat.card_prod,Nat.card_prod,Nat.card_sum,Nat.card_perm,Nat.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add hY hN)
      _ = _ := by decide
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]
    exact Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.gWith_order32256_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order32256_simple_le
