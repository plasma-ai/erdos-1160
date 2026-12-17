module

public import Erdos1160.OrderOneHundredSixtyEightSylow

/-!
# Generation by a Sylow normalizer at order one hundred sixty-eight

When a Sylow seven subgroup is nonnormal, adjoining an element outside its
normalizer generates the entire group.
-/

@[expose] public section

namespace Erdos1160

/-- A subgroup of order twenty-one that normalizes a nonnormal Sylow seven
subgroup generates the whole group together with any element outside it. -/
theorem closure_union_normalizer_sylow_seven_eq_top {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 168) [Fact (Nat.Prime 7)] (P : Sylow 7 G)
    (hcount : Nat.card (Sylow 7 G) = 8) (t : G)
    (ht : t ∉ Subgroup.normalizer (P : Set G)) :
    Subgroup.closure ((Subgroup.normalizer (P : Set G) : Set G) ∪ {t}) = ⊤ := by
  let N := Subgroup.normalizer (P : Set G)
  let K := Subgroup.closure ((N : Set G) ∪ {t})
  have hNK : N ≤ K := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hPK : (P : Subgroup G) ≤ K := Subgroup.le_normalizer.trans hNK
  have htK : t ∈ K := Subgroup.subset_closure (Or.inr rfl)
  let Q := P.subtype hPK
  have hQ : Nat.card Q = 7 := by
    have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 24) hG (by decide)).1
    rw [Sylow.coe_subtype, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPK).toEquiv]
    exact hP
  have hK_dvd : Nat.card K ∣ 168 := hG ▸ K.card_subgroup_dvd_card
  have hindex_prod : 7 * Q.index = Nat.card K := by
    simpa only [hQ] using Q.card_mul_index
  have hindex : Q.index ∣ 24 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp
    exact hindex_prod ▸ hK_dvd
  have hcountK := card_sylow_seven_eq_one_or_eight Q hindex
  have hcountK8 : Nat.card (Sylow 7 K) = 8 := hcountK.resolve_left (fun hc => by
    let : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp hc.le
    have hn : ((P : Subgroup G).subgroupOf K).Normal := Q.normal_of_subsingleton
    exact ht ((Subgroup.normal_subgroupOf_iff_le_normalizer hPK).mp hn htK))
  have hN : Nat.card N = 21 := by
    have hn := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hcount, hG] at hn
    omega
  have hQN : Nat.card (Subgroup.normalizer (Q : Set K)) = 21 := by
    change Nat.card (Subgroup.normalizer (((P : Subgroup G).subgroupOf K) : Set K)) = 21
    rw [← Subgroup.subgroupOf_normalizer_eq hPK]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv).trans hN
  have hK : Nat.card K = 168 := by
    have hprod := (Subgroup.normalizer (Q : Set K)).card_mul_index
    rw [hQN, ← Q.card_eq_index_normalizer, hcountK8] at hprod
    exact hprod.symm
  exact K.eq_top_of_card_eq (hK.trans hG.symm)

/-- info: 'Erdos1160.closure_union_normalizer_sylow_seven_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closure_union_normalizer_sylow_seven_eq_top

end Erdos1160
