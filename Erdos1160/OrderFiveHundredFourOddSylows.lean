module

public import Erdos1160.OrderFiveHundredFourSimpleSylow
public import Erdos1160.SimpleAbelianSylowTransfer
public import Erdos1160.TISylowCount

/-!
# The odd Sylow subgroups of a simple group of order 504

A Sylow three subgroup has trivial intersection with its distinct conjugates.
An odd Sylow subgroup is the centralizer of each of its nonidentity elements.
-/

@[expose] public section

open scoped IsMulCommutative Pointwise

namespace Erdos1160

private theorem exists_sylow_inverter {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsMulCommutative P]
    (hP : (P : Subgroup G) ≠ ⊤) (hodd : ¬ 2 ∣ Nat.card P)
    (hN : Nat.card (Subgroup.normalizer (P : Set G)) = 2 * Nat.card P) :
    ∃ t ∈ Subgroup.normalizer (P : Set G), ∀ x ∈ P, t * x * t⁻¹ = x⁻¹ := by
  let N := Subgroup.normalizer (P : Set G)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv : 2 ∣ Nat.card N := hN ▸ dvd_mul_right 2 (Nat.card P)
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 hdiv
  have htord : orderOf (t : G) = 2 := (Subgroup.orderOf_coe t).trans ht
  have htP : (t : G) ∉ P := fun h => hodd (htord ▸ P.toSubgroup.orderOf_dvd_natCard h)
  have ht2 : (t : G) * t = 1 := by
    rw [← pow_two, ← htord, pow_orderOf_eq_one]
  exact ⟨t, t.property, fun _ hx =>
    sylow_abelian_normalizer_involution_inverts P hP hN t.property htP ht2 hx⟩

private theorem normalizer_not_top_of_zpowers_card_three {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 504) {x : G} (hx : orderOf x = 3) :
    Subgroup.normalizer (Subgroup.zpowers x : Set G) ≠ ⊤ := by
  intro ht
  let : (Subgroup.zpowers x).Normal := Subgroup.normalizer_eq_top_iff.mp ht
  have hc : Nat.card (Subgroup.zpowers x) = 3 := (Nat.card_zpowers x).trans hx
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers x) with h | h
  · rw [h, Subgroup.card_bot] at hc
    contradiction
  · rw [h, Subgroup.card_top, hG] at hc
    contradiction

/-- Two distinct Sylow three subgroups of a simple group of order 504
have no common nonidentity element. -/
theorem order_five_hundred_four_simple_sylow_three_ti {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 504)
    {P Q : Sylow 3 G} {x : G} (hx : x ≠ 1) (hPx : x ∈ P) (hQx : x ∈ Q) : P = Q := by
  by_contra hPQ
  have hP := sylowThree_card_of_order504 hG P
  have hQ := sylowThree_card_of_order504 hG Q
  have hPtop : (P : Subgroup G) ≠ ⊤ := by
    intro h
    rw [h, Subgroup.card_top, hG] at hP
    contradiction
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hQ
  have hxdvd : orderOf x ∣ 9 := hP ▸ P.toSubgroup.orderOf_dvd_natCard hPx
  have hxord : orderOf x = 3 := by
    have hcase : ∀ n : Fin 10, n.val ∣ 9 → n.val ≠ 1 → n.val = 3 ∨ n.val = 9 := by decide
    rcases hcase ⟨orderOf x, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hxdvd)⟩ hxdvd
        (fun h => hx (orderOf_eq_one_iff.mp h)) with h | h
    · exact h
    · have hX : Nat.card (Subgroup.zpowers x) = 9 := (Nat.card_zpowers x).trans h
      have hXP : Subgroup.zpowers x = (P : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hPx) (hP.trans hX.symm).le
      have hXQ : Subgroup.zpowers x = (Q : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hQx) (hQ.trans hX.symm).le
      exact (hPQ (Sylow.ext (hXP.symm.trans hXQ))).elim
  let C := Subgroup.centralizer ({x} : Set G)
  let N := Subgroup.normalizer (Subgroup.zpowers x : Set G)
  have hCN : C ≤ N := by
    change Subgroup.centralizer ({x} : Set G) ≤ Subgroup.normalizer (Subgroup.zpowers x : Set G)
    rw [← Subgroup.centralizer_closure, ← Subgroup.zpowers_eq_closure]
    exact Subgroup.centralizer_le_normalizer _
  have hNmax : Nat.card N ≤ 56 := by
    have hindex := order_five_hundred_four_simple_index_ge_nine hG N
      (normalizer_not_top_of_zpowers_card_three hG hxord)
    have h := Nat.mul_le_mul_left (Nat.card N) hindex
    rw [N.card_mul_index, hG] at h
    omega
  have hPC : (P : Subgroup G) ≤ C := fun _ hy =>
    Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mul_comm ⟨_, hy⟩ (⟨x, hPx⟩ : P)))
  have hQC : (Q : Subgroup G) ≤ C := fun _ hy =>
    Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mul_comm ⟨_, hy⟩ (⟨x, hQx⟩ : Q)))
  have hCgt : 9 < Nat.card C := by
    refine lt_of_le_of_ne (hP ▸ Subgroup.card_le_of_le hPC) fun he => ?_
    have hp : (P : Subgroup G) = C := Subgroup.eq_of_le_of_card_ge hPC (he.symm.trans hP.symm).le
    have hq : (Q : Subgroup G) = C := Subgroup.eq_of_le_of_card_ge hQC (he.symm.trans hQ.symm).le
    exact hPQ (Sylow.ext (hp.trans hq.symm))
  have hCchoice : Nat.card C = 18 ∨ Nat.card C = 36 := by
    have hcases : ∀ n : Fin 57, 9 < n.val → 9 ∣ n.val → n.val ∣ 504 → n.val = 18 ∨ n.val = 36 := by decide
    exact hcases ⟨Nat.card C, Nat.lt_succ_of_le ((Subgroup.card_le_of_le hCN).trans hNmax)⟩ hCgt
      (hP ▸ Subgroup.card_dvd_of_le hPC) (hG ▸ C.card_subgroup_dvd_card)
  rcases hCchoice with hC18 | hC36
  · let P' := P.subtype hPC
    let Q' := Q.subtype hQC
    have hcardP' : Nat.card P' = 9 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans hP
    have hindexP' : P'.index = 2 := by
      have h := P'.card_mul_index
      rw [hcardP', hC18] at h
      omega
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (hindexP' ▸ P'.card_dvd_index)
    have hm := card_sylow_modEq_one 3 C
    change Nat.card (Sylow 3 C) % 3 = 1 at hm
    have h1 : Nat.card (Sylow 3 C) = 1 := by omega
    let : Subsingleton (Sylow 3 C) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact hPQ (Sylow.subtype_injective (Subsingleton.elim P' Q'))
  · have hNC : Nat.card (Subgroup.normalizer (P : Set G)) = 2 * Nat.card P := by
      rw [order_five_hundred_four_simple_card_normalizer_three hG P, hP]
    obtain ⟨t, _, hinv⟩ := exists_sylow_inverter P hPtop (by rw [hP]; decide) hNC
    have htN : t ∈ N := by
      apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
      change (Subgroup.zpowers x).map (MulAut.conj t).toMonoidHom = Subgroup.zpowers x
      rw [MonoidHom.map_zpowers]
      change Subgroup.zpowers (t * x * t⁻¹) = Subgroup.zpowers x
      rw [hinv x hPx, Subgroup.zpowers_inv]
    have htC : t ∉ C := fun h => by
      have he : t * x * t⁻¹ = x := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp h, mul_assoc, mul_inv_cancel, mul_one]
      have hx2 : x ^ 2 = 1 := by
        rw [pow_two]
        simpa only [(hinv x hPx).symm.trans he] using inv_mul_cancel x
      have hd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
      rw [hxord] at hd
      exact (by decide : ¬ 3 ∣ 2) hd
    have hC_lt_N : C < N := lt_of_le_of_ne hCN (fun he => htC (he.symm ▸ htN))
    have hlt : Nat.card C < Nat.card N := lt_of_le_of_ne (Subgroup.card_le_of_le hCN)
      (fun he => hC_lt_N.ne (Subgroup.eq_of_le_of_card_ge hCN he.ge))
    obtain ⟨k, hmul⟩ := hC36 ▸ Subgroup.card_dvd_of_le hCN
    omega

/-- The centralizer of a nonidentity element in a Sylow three subgroup is
that Sylow subgroup. -/
theorem order_five_hundred_four_centralizer_of_sylow_three {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 504) (P : Sylow 3 G)
    {x : G} (hx : x ≠ 1) (hPx : x ∈ P) : Subgroup.centralizer ({x} : Set G) = P := by
  let C := Subgroup.centralizer ({x} : Set G)
  let N := Subgroup.normalizer (P : Set G)
  have hP := sylowThree_card_of_order504 hG P
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
  have hPC : (P : Subgroup G) ≤ C := fun _ hy =>
    Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mul_comm ⟨_, hy⟩ (⟨x, hPx⟩ : P)))
  have hCN : C ≤ N := by
    intro t ht
    have he : t * x * t⁻¹ = x := by
      rw [Subgroup.mem_centralizer_singleton_iff.mp ht, mul_assoc, mul_inv_cancel, mul_one]
    have hx' : x ∈ (t • P : Sylow 3 G) := by
      change x ∈ ((t • P : Sylow 3 G) : Set G)
      rw [Sylow.coe_smul]
      exact he ▸ Set.smul_mem_smul_set hPx
    exact Sylow.smul_eq_iff_mem_normalizer.mp (order_five_hundred_four_simple_sylow_three_ti hG hx hx' hPx)
  have hPtop : (P : Subgroup G) ≠ ⊤ := by
    intro h
    rw [h, Subgroup.card_top, hG] at hP
    contradiction
  have hNcard := order_five_hundred_four_simple_card_normalizer_three hG P
  have hNC : Nat.card N = 2 * Nat.card P := by rw [hP]; exact hNcard
  obtain ⟨t, htN, hinv⟩ := exists_sylow_inverter P hPtop (by rw [hP]; decide) hNC
  have hC_ne : C ≠ N := fun h => by
    have htC : t ∈ C := h.symm ▸ htN
    have he : t * x * t⁻¹ = x := by
      rw [Subgroup.mem_centralizer_singleton_iff.mp htC, mul_assoc, mul_inv_cancel, mul_one]
    have hx2 : x ^ 2 = 1 := by
      rw [pow_two]
      simpa only [(hinv x hPx).symm.trans he] using inv_mul_cancel x
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx2) (hP ▸ P.toSubgroup.orderOf_dvd_natCard hPx)
    exact hx (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
  have hClt : Nat.card C < 18 :=
    (lt_of_le_of_ne (Subgroup.card_le_of_le hCN)
      (fun he => hC_ne (Subgroup.eq_of_le_of_card_ge hCN he.ge))).trans_eq hNcard
  obtain ⟨k, hcard⟩ := hP ▸ Subgroup.card_dvd_of_le hPC
  have hCcard : Nat.card C = 9 := by
    have hp : 0 < Nat.card C := Nat.card_pos
    omega
  exact (Subgroup.eq_of_le_of_card_ge hPC (hCcard.trans hP.symm).le).symm

end Erdos1160

/-- info: 'Erdos1160.order_five_hundred_four_simple_sylow_three_ti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_simple_sylow_three_ti

/-- info: 'Erdos1160.order_five_hundred_four_centralizer_of_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_centralizer_of_sylow_three
