module

public import Erdos1160.GeneratingPrimePairBinaryBound
public import Erdos1160.CrossSylowAction
public import Erdos1160.SylowMarkedTwoGenerators

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A prime-order generator inside H gives a local normalizer whose order divides both the local group order and the ambient normalizer order. -/
theorem exists_local_prime_normalizer_divisor {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hP : ∀ P : Sylow p G, Nat.card P = p) (H : Subgroup G) {x : G} (hx : orderOf x = p) (hxH : x ∈ H) :
    ∃ v ∈ (Nat.card G / Nat.card (Sylow p G)).divisors, p ∣ v ∧ v ∣ Nat.card H ∧ Nat.card H/v ≡ 1 [MOD p] := by
  let R := zpowers x
  have hR : Nat.card R = p := (Nat.card_zpowers x).trans hx
  have hpow : IsPGroup p R := IsPGroup.of_card (n := 1) (by simpa using hR)
  obtain ⟨P,hRP⟩ := hpow.exists_le_sylow
  have he : R = P.toSubgroup := eq_of_le_of_card_ge hRP (by rw [hR,hP])
  have hPH : P.toSubgroup ≤ H := he ▸ zpowers_le.mpr hxH
  let A := P.subtype hPH
  let M := normalizer (A : Set H)
  have hA : Nat.card A = p := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P)
  have hmapA : A.toSubgroup.map H.subtype = P.toSubgroup := map_subgroupOf_eq_of_le hPH
  have hmap : M.map H.subtype ≤ normalizer (P : Set G) := by
    rw [← P.coe_coe,← hmapA]
    exact le_normalizer_map H.subtype
  have hdiv := card_dvd_of_le hmap
  rw [card_map_of_injective H.subtype_injective] at hdiv
  have hN : Nat.card (normalizer (P : Set G)) = Nat.card G / Nat.card (Sylow p G) := by
    rw [P.card_eq_index_normalizer,← (normalizer (P : Set G)).card_mul_index,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (normalizer (P : Set G)).index_ne_zero_of_finite)]
  refine ⟨Nat.card M,Nat.mem_divisors.mpr ⟨hdiv.trans hN.dvd,hN ▸ Nat.card_pos.ne'⟩,
    hA ▸ card_dvd_of_le (show A.toSubgroup ≤ M from le_normalizer),M.card_subgroup_dvd_card,?_⟩
  have hi : Nat.card H / Nat.card M = Nat.card (Sylow p H) :=
    M.index_eq_card_div.symm.trans A.card_eq_index_normalizer.symm
  rw [hi]
  exact card_sylow_modEq_one p H

/-- An order-divisor test that forces every marked pair to generate a finite simple group. -/
theorem prime_pair_generates_of_local_normalizers {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hG : Nat.card G = n)
    (hP : ∀ P : Sylow p G, Nat.card P = p) (hQ : ∀ Q : Sylow q G, Nat.card Q = q)
    (ht : ∀ d ∈ n.divisors, d < n → (n/d ≤ 4 → n ∣ (n/d).factorial) →
      ∀ v ∈ (n/Nat.card (Sylow p G)).divisors, p ∣ v → v ∣ d → d/v ≡ 1 [MOD p] →
      ∀ w ∈ (n/Nat.card (Sylow q G)).divisors, q ∣ w → w ∣ d → d/w ≡ 1 [MOD q] → False)
    (x y : G) (hx : orderOf x = p) (hy : orderOf y = q) : zpowers x ⊔ zpowers y = ⊤ := by
  let H := zpowers x ⊔ zpowers y
  by_contra hne
  obtain ⟨v,hv,hp,hd,hmod⟩ := exists_local_prime_normalizer_divisor hP H hx ((show zpowers x ≤ H from le_sup_left) (mem_zpowers x))
  obtain ⟨w,hw,hq,he,hmod'⟩ := exists_local_prime_normalizer_divisor hQ H hy ((show zpowers y ≤ H from le_sup_right) (mem_zpowers y))
  obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hne rfl
  have hfac := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm,Nat.card_fin,H.index_eq_card_div,hG] at hfac
  rw [hG] at hv hw
  exact ht _ (Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card,hG ▸ Nat.card_pos.ne'⟩)
    ((card_lt_of_lt (lt_top_iff_ne_top.mpr hne)).trans_eq (card_top.trans hG)) (fun _ => hfac)
    v hv hp hd hmod w hw hq he hmod'

end Erdos1160
