module

public import Erdos1160.Order12600SimpleActions
public import Erdos1160.Order12600LargeSeven
public import Erdos1160.Order12600Fifty
public import Erdos1160.OrderThreeHundredCentral
public import Erdos1160.OrderThreeHundredSylow
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Subgroup Finset Equiv Erdos1160.SeedThirteen

namespace Erdos1160.Order12600

def Marked (d q r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  (∃ f : G →* Perm (Fin d), Function.Injective f) ∧
    ∀ P : Sylow 5 G, Nat.card P = 25 ∧ ∃ t u : G, orderOf t = q ∧ orderOf u = r ∧
      (P.toSubgroup ⊔ zpowers t) ⊔ zpowers u = ⊤

def ThreeHundred (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ K : Subgroup G, IsCoatom K ∧ K.index = 42 ∧
    Nonempty (K ≃* Multiplicative (ZMod 5) × alternatingGroup (Fin 5))

private def Small (d : ℕ) (G : FiniteGrp.{0}) : Prop := ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ d

private theorem action {G : FiniteGrp.{0}} [IsSimpleGroup G] {d : ℕ} (h : Small d G) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  obtain ⟨H,hH,hi⟩ := h
  exact exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index H hH rfl)

private theorem extend {G : FiniteGrp.{0}} [IsSimpleGroup G] (H : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ z : G, orderOf z = p ∧ (H ⊔ zpowers z = ⊤ ∨ Nat.card H * p ≤ Nat.card ↥(H ⊔ zpowers z)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
  by_cases he : H = ⊤
  · exact ⟨x,hx,Or.inl (by rw [he,top_sup_eq])⟩
  obtain ⟨y,hy,hn⟩ := prime_order_outside hp x hx H he
  exact ⟨y,hy,Or.inr (card_mul_prime_le_of_adjoin hp le_sup_left hy hn
    ((show zpowers y ≤ H ⊔ zpowers y from le_sup_right) (mem_zpowers y)))⟩

private theorem proper_bounds {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 12600)
    (L : Subgroup G) (hne : L ≠ ⊤) :
    Nat.card L ∈ socleFactoredDivisors 12600 ∧ 1 < 12600 / Nat.card L ∧
      (12600 / Nat.card L ≤ 12 → 12600 ∣ (12600 / Nat.card L).factorial) := by
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
    (fun he => hne (top_le_iff.mp (he ▸ L.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial L
  rw [← index_eq_card,hc,index_bot,hG] at hf
  have hi := one_lt_index_of_ne_top hne
  rw [L.index_eq_card_div,hG] at hf hi
  exact ⟨socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hG ▸ L.card_subgroup_dvd_card,by decide⟩,hi,fun _ => hf⟩

private theorem five_card {G : FiniteGrp.{0}} (hG : Nat.card G = 12600) (P : Sylow 5 G) :
    Nat.card P = 25 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 504) hG (by decide)).1

private theorem mover {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 12600) (P : Sylow 5 G)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ 12600) :
    ∃ z : G, orderOf z = p ∧ z ∉ normalizer (P : Set G) ∧
      275 ≤ Nat.card ↥(P.toSubgroup ⊔ zpowers z) ∧ Nat.card ↥(P.toSubgroup ⊔ zpowers z) ≠ 350 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hP := five_card hG P
  have hN : normalizer (P : Set G) ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hb
    · rw [hb,card_bot] at hP; contradiction
    · rw [hb,card_top,hG] at hP; contradiction
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hG ▸ hd)
  obtain ⟨z,hz,hout⟩ := prime_order_outside hp a ha _ hN
  let K := P.toSubgroup ⊔ zpowers z
  have hPK : P.toSubgroup ≤ K := le_sup_left
  have hzK : z ∈ K := (show zpowers z ≤ K from le_sup_right) (mem_zpowers z)
  have hzP : (z • P).toSubgroup ≤ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact K.mul_mem (K.mul_mem hzK (hPK hx)) (K.inv_mem hzK)
  have hne : P ≠ z • P := fun he => hout (Sylow.smul_eq_iff_mem_normalizer.mp he.symm)
  refine ⟨z,hz,hout,?_,?_⟩
  · by_contra! hh
    exact hne (sylow_five_eq_in_small_subgroup hh hP hPK hzP)
  · intro h350
    let U := P.subtype hPK
    have hU : Nat.card U = 25 := (Nat.card_congr (subgroupOfEquivOfLe hPK).toEquiv).trans hP
    have hdiv := U.card_dvd_index
    rw [index_eq_card_div,hU,h350] at hdiv
    have ht : ∀ r ∈ (14 : ℕ).divisors, r ≡ 1 [MOD 5] → r = 1 := by decide
    have he := ht _ (Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) (card_sylow_modEq_one 5 K)
    let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp he.le
    exact hne (Sylow.subtype_injective (Subsingleton.elim U ((z • P).subtype hzP)))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem small_twelve {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 12600)
    (hs : Small 12 G) : Marked 12 7 7 G := by
  refine ⟨action hs,fun P => ⟨five_card hG P,?_⟩⟩
  obtain ⟨t,ht,htK⟩ := extend P.toSubgroup Nat.prime_seven (hG ▸ (by decide : 7 ∣ 12600))
  let K := P.toSubgroup ⊔ zpowers t
  obtain ⟨u,hu,huL⟩ := extend K Nat.prime_seven (hG ▸ (by decide : 7 ∣ 12600))
  refine ⟨t,u,ht,hu,?_⟩
  let L := K ⊔ zpowers u
  by_contra hne
  have hK : K ≠ ⊤ := fun he => hne (by change K ⊔ zpowers u = ⊤; rw [he,top_sup_eq])
  have hh := (Nat.mul_le_mul_right 7 (htK.resolve_left hK)).trans (huL.resolve_left hne)
  rw [five_card hG P] at hh
  have h25 : 25 ∣ Nat.card L := five_card hG P ▸ card_dvd_of_le
    (show P.toSubgroup ≤ L from (show P.toSubgroup ≤ K from le_sup_left).trans le_sup_left)
  obtain ⟨hm,hi,hf⟩ := proper_bounds hG L hne
  have he : ∀ k ∈ socleFactoredDivisors 12600, 1 < 12600 / k → (12600 / k ≤ 12 → 12600 ∣ (12600/k).factorial) →
      25 ∣ k → ¬ 25 * 7 * 7 ≤ k := by decide +kernel
  exact he _ hm hi hf h25 hh

private theorem small_twenty_one {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 12600)
    (hs : Small 21 G) (h12 : ¬ Small 12 G) : Marked 21 7 2 G := by
  refine ⟨action hs,fun P => ⟨five_card hG P,?_⟩⟩
  obtain ⟨t,ht,_,h275,h350⟩ := mover hG P Nat.prime_seven (by decide)
  let K := P.toSubgroup ⊔ zpowers t
  have h25 : 25 ∣ Nat.card K := five_card hG P ▸ card_dvd_of_le (show P.toSubgroup ≤ K from le_sup_left)
  have h7 : 7 ∣ Nat.card K := ht ▸ K.orderOf_dvd_natCard ((show zpowers t ≤ K from le_sup_right) (mem_zpowers t))
  have h525 : 525 ≤ Nat.card K := by
    have he : ∀ k ∈ socleFactoredDivisors 12600, 25 ∣ k → 7 ∣ k → 275 ≤ k → k ≠ 350 → 525 ≤ k := by decide +kernel
    exact he _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hG ▸ K.card_subgroup_dvd_card,by decide⟩) h25 h7 h275 h350
  obtain ⟨u,hu,huL⟩ := extend K Nat.prime_two (hG ▸ (by decide : 2 ∣ 12600))
  refine ⟨t,u,ht,hu,?_⟩
  let L := K ⊔ zpowers u
  by_contra hne
  have hh := (Nat.mul_le_mul_right 2 h525).trans (huL.resolve_left hne)
  have hb := (Nat.mul_le_mul_right L.index hh).trans_eq (L.card_mul_index.trans hG)
  exact h12 ⟨L,hne,by omega⟩

private theorem small_twenty_eight {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 12600)
    (hs : Small 28 G) (h21 : ¬ Small 21 G) : Marked 28 2 2 G := by
  refine ⟨action hs,fun P => ⟨five_card hG P,?_⟩⟩
  obtain ⟨t,ht,_,h275,_⟩ := mover hG P Nat.prime_two (by decide)
  let K := P.toSubgroup ⊔ zpowers t
  obtain ⟨u,hu,huL⟩ := extend K Nat.prime_two (hG ▸ (by decide : 2 ∣ 12600))
  refine ⟨t,u,ht,hu,?_⟩
  let L := K ⊔ zpowers u
  by_contra hne
  have hh := (Nat.mul_le_mul_right 2 h275).trans (huL.resolve_left hne)
  have hi : 21 < 12600 / Nat.card L := by
    have h := not_le.mp (fun h => h21 ⟨L,hne,h⟩)
    rwa [L.index_eq_card_div,hG] at h
  have he : ∀ k ∈ socleFactoredDivisors 12600, 21 < 12600/k → ¬ 550 ≤ k := by decide +kernel
  exact he _ (proper_bounds hG L hne).1 hi hh

private theorem small_forty_two {G : FiniteGrp.{0}} [IsSimpleGroup G] (hG : Nat.card G = 12600)
    (hs : Small 42 G) (h28 : ¬ Small 28 G) : ThreeHundred G ∨ Marked 42 2 1 G := by
  by_cases hC : ThreeHundred G
  · exact Or.inl hC
  refine Or.inr ⟨action hs,fun P => ⟨five_card hG P,?_⟩⟩
  obtain ⟨t,ht,hout,h275,h350⟩ := mover hG P Nat.prime_two (by decide)
  refine ⟨t,1,ht,orderOf_one,?_⟩
  rw [zpowers_one_eq_bot,sup_bot_eq]
  let K := P.toSubgroup ⊔ zpowers t
  have hPK : P.toSubgroup ≤ K := le_sup_left
  have htK : t ∈ K := (show zpowers t ≤ K from le_sup_right) (mem_zpowers t)
  by_contra hne
  have hi : 28 < 12600 / Nat.card K := by
    have h := not_le.mp (fun h => h28 ⟨K,hne,h⟩)
    rwa [K.index_eq_card_div,hG] at h
  have he : ∀ k ∈ socleFactoredDivisors 12600, 28 < 12600/k → 25 ∣ k → 275 ≤ k → k ≠ 350 → k = 300 := by decide +kernel
  have hK := he _ (proper_bounds hG K hne).1 hi (five_card hG P ▸ card_dvd_of_le hPK) h275 h350
  have hmax : IsCoatom K := by
    refine ⟨hne,fun M hKM => ?_⟩
    by_contra hm
    have hd := hK ▸ card_dvd_of_le hKM.le
    have hk := hK ▸ card_lt_of_lt hKM
    have hbig : 28 < 12600 / Nat.card M := by
      have h := not_le.mp (fun h => h28 ⟨M,hm,h⟩)
      rwa [M.index_eq_card_div,hG] at h
    have hh : ∀ k ∈ socleFactoredDivisors 12600, 300 ∣ k → 300 < k → ¬ 28 < 12600/k := by decide +kernel
    exact hh _ (proper_bounds hG M hm).1 hd hk hbig
  rcases order_three_hundred_sylow_five_cases hK with ⟨B,hBn,hB⟩ | ⟨B,hBn,hB,⟨e⟩⟩
  · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let V : Sylow 5 K := Sylow.ofCard B (by rw [hB,hK]; decide +kernel)
    let : Unique (Sylow 5 K) := V.unique_of_normal hBn
    let U := P.subtype hPK
    have hUN : U.toSubgroup.Normal := U.normal_of_subsingleton
    exact hout ((normal_subgroupOf_iff_le_normalizer hPK).mp hUN htK)
  · exact hC ⟨inferInstance,K,hmax,by rw [K.index_eq_card_div,hG,hK],
      order_three_hundred_mulEquiv_cyclic_five_prod_alternating_five hK B hB e⟩

theorem class_cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 12600) :
    Fifty G ∨ Marked 12 7 7 G ∨ Marked 21 7 2 G ∨ Marked 28 2 2 G ∨ ThreeHundred G ∨ Marked 42 2 1 G := by
  by_cases h12 : Small 12 G
  · exact Or.inr (Or.inl (small_twelve hG h12))
  by_cases h21 : Small 21 G
  · exact Or.inr (Or.inr (Or.inl (small_twenty_one hG h21 h12)))
  by_cases h28 : Small 28 G
  · exact Or.inr (Or.inr (Or.inr (Or.inl (small_twenty_eight hG h28 h21))))
  by_cases h42 : Small 42 G
  · exact Or.inr (Or.inr (Or.inr (Or.inr (small_forty_two hG h42 h28))))
  rcases small_action_or_sylow_counts G hG with ⟨H,hn,hd⟩ | ⟨h5,h50 | h225,hti⟩
  · have he : ∀ i ∈ ([12,14,21,24,28,42] : List ℕ).toFinset, i ≤ 42 := by decide
    exact (h42 ⟨H,hn,he _ hd⟩).elim
  · exact Or.inl ⟨inferInstance,h50,h5,fun H hn => not_le.mp (fun hi => h42 ⟨H,hn,hi⟩)⟩
  · obtain ⟨H,hn,hi⟩ := small_index_of_large_seven G hG h5 h225 (fun hx hu hv => hti hx hu hv)
    exact (h42 ⟨H,hn,by omega⟩).elim

end Erdos1160.Order12600

/-- info: 'Erdos1160.Order12600.class_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12600.class_cover
