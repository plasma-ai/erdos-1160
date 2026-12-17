module

public import Erdos1160.GroupExtensionCount

/-!
# Extension charts with a cyclic quotient above a lifted subgroup

The paired kernel and the paired homomorphic lifts of a subgroup form a
normal subgroup of the group generated together with the last pair of
lifts. Agreement of the lift power bounds the cyclic quotient.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem card_sup_le_of_le_normalizer {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) (h : B ≤ normalizer (A : Set G)) :
    Nat.card (A ⊔ B : Subgroup G) ≤ Nat.card A * Nat.card B := by
  let H := A ⊔ B
  have hA : A ≤ H := le_sup_left
  have hB : B ≤ H := le_sup_right
  let : (A.subgroupOf H).Normal :=
    (normal_subgroupOf_iff_le_normalizer hA).mpr (sup_le A.le_normalizer h)
  have htop : A.subgroupOf H ⊔ B.subgroupOf H = ⊤ := by
    rw [← subgroupOf_sup hA hB]
    exact subgroupOf_self H
  let f (p : A × B) : H := ⟨p.1.val * p.2.val, mul_mem_sup p.1.property p.2.property⟩
  have hf : Function.Surjective f := by
    intro x
    have hx : x ∈ A.subgroupOf H ⊔ B.subgroupOf H := htop ▸ mem_top x
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_left.mp hx
    exact ⟨(⟨a.val, ha⟩, ⟨b.val, hb⟩), hab⟩
  simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective f hf

private theorem card_sup_zpowers_le_of_pow_mem {G : Type*} [Group G] [Finite G]
    (D : Subgroup G) (w : G) {d : ℕ} (hd : 0 < d)
    (hn : w ∈ normalizer (D : Set G)) (hw : w ^ d ∈ D) :
    Nat.card (D ⊔ zpowers w : Subgroup G) ≤ Nat.card D * d := by
  let J := D ⊔ zpowers w
  let L := D.subgroupOf J
  have hD : D ≤ J := le_sup_left
  have hZ : zpowers w ≤ J := le_sup_right
  let : L.Normal := (normal_subgroupOf_iff_le_normalizer hD).mpr
    (sup_le D.le_normalizer (zpowers_le.mpr hn))
  let v : J := ⟨w, hZ (mem_zpowers w)⟩
  let π := QuotientGroup.mk' L
  have htop : L ⊔ zpowers v = ⊤ := by
    have hW : (zpowers w).subgroupOf J = zpowers v := by
      apply map_injective J.subtype_injective
      rw [map_subgroupOf_eq_of_le hZ, MonoidHom.map_zpowers]
      rfl
    rw [← hW, ← subgroupOf_sup hD hZ]
    exact subgroupOf_self J
  have hker : L.map π = ⊥ :=
    (map_eq_bot_iff L).mpr (le_of_eq (QuotientGroup.ker_mk' L).symm)
  have hπ := congrArg (Subgroup.map π) htop
  rw [Subgroup.map_sup, hker, bot_sup_eq, MonoidHom.map_zpowers,
    Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective L)] at hπ
  have hpow : π v ^ d = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (N := L) (v ^ d)).mpr hw
  have hquot : Nat.card (J ⧸ L) ≤ d := by
    rw [← Subgroup.card_top (G := J ⧸ L), ← hπ, Nat.card_zpowers]
    exact Nat.le_of_dvd hd (orderOf_dvd_of_pow_eq_one hpow)
  have hL : Nat.card L = Nat.card D :=
    (Nat.card_congr (Subgroup.equivMapOfInjective L J.subtype J.subtype_injective).toEquiv).trans
      (congrArg (fun U : Subgroup G => Nat.card U) (map_subgroupOf_eq_of_le hD))
  rw [L.card_eq_card_quotient_mul_card_subgroup, hL, mul_comm]
  exact Nat.mul_le_mul_left _ hquot

private theorem surjective_of_kernel_and_subgroup_lift {N E Q H : Type*}
    [Group N] [Group E] [Group Q] [Group H] (S : GroupExtension N E Q) (f : H →* E)
    (P : Subgroup Q) (z : Q) (hgen : P ⊔ zpowers z = ⊤)
    (hker : S.inl.range ≤ f.range) (hP : P ≤ f.range.map S.rightHom)
    (hz : z ∈ f.range.map S.rightHom) : Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  have hmap : f.range.map S.rightHom = ⊤ :=
    top_unique (hgen ▸ sup_le hP (zpowers_le.mpr hz))
  have hker' : S.rightHom.ker ≤ f.range := S.range_inl_eq_ker_rightHom ▸ hker
  rw [← comap_map_eq_self hker', hmap, comap_top]

/-- Matched subgroup lifts, conjugation actions and a cyclic lift power
determine the extension up to isomorphism. -/
theorem mulEquiv_of_same_normal_subgroup_lift_data {N E E' Q : Type*}
    [Group N] [Group E] [Group E'] [Group Q] [Finite N] [Finite E] [Finite E'] [Finite Q]
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q)
    (P : Subgroup Q) (z : Q) {d : ℕ} (hd : 0 < d)
    (hQ : Nat.card Q = Nat.card P * d) (hgen : P ⊔ zpowers z = ⊤)
    (lS : P →* E) (lT : P →* E') (yS : E) (yT : E') (c : N)
    (hlS : ∀ p : P, S.rightHom (lS p) = p.val)
    (hlT : ∀ p : P, T.rightHom (lT p) = p.val)
    (hyS : S.rightHom yS = z) (hyT : T.rightHom yT = z)
    (hactP : ∀ p : P, S.conjAct (lS p) = T.conjAct (lT p))
    (hactY : S.conjAct yS = T.conjAct yT)
    (hconj : ∀ p : P, ∃ q : P, yS * lS p * yS⁻¹ = lS q ∧ yT * lT p * yT⁻¹ = lT q)
    (hpowS : yS ^ d = S.inl c) (hpowT : yT ^ d = T.inl c) : Nonempty (E ≃* E') := by
  let a := S.inl.prod T.inl
  let b := lS.prod lT
  let A := a.range
  let B := b.range
  let D := A ⊔ B
  let w := (yS, yT)
  let J := D ⊔ zpowers w
  have hBA : B ≤ normalizer (A : Set (E × E')) := by
    rintro _ ⟨p, rfl⟩
    apply mem_normalizer_fintype
    rintro _ ⟨n, rfl⟩
    refine ⟨S.conjAct (lS p) n, Prod.ext ?_ ?_⟩
    · simpa [a, b] using (S.inl_conjAct_comm (e := lS p) (n := n))
    · rw [hactP p]
      simpa [a, b] using (T.inl_conjAct_comm (e := lT p) (n := n))
  have hwA : w ∈ normalizer (A : Set (E × E')) := by
    apply mem_normalizer_fintype
    rintro _ ⟨n, rfl⟩
    refine ⟨S.conjAct yS n, Prod.ext ?_ ?_⟩
    · simpa [a, w] using (S.inl_conjAct_comm (e := yS) (n := n))
    · rw [hactY]
      simpa [a, w] using (T.inl_conjAct_comm (e := yT) (n := n))
  have hwB : w ∈ normalizer (B : Set (E × E')) := by
    apply mem_normalizer_fintype
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hS, hT⟩ := hconj p
    exact ⟨q, Prod.ext hS.symm hT.symm⟩
  have hwD : w ∈ normalizer (D : Set (E × E')) := by
    rw [mem_normalizer_iff_map_conj_eq, Subgroup.map_sup,
      mem_normalizer_iff_map_conj_eq.mp hwA, mem_normalizer_iff_map_conj_eq.mp hwB]
  have hAD : A ≤ D := le_sup_left
  have hBD : B ≤ D := le_sup_right
  have hDJ : D ≤ J := le_sup_left
  have hZJ : zpowers w ≤ J := le_sup_right
  have hpow : w ^ d ∈ D := hAD ⟨c, Prod.ext hpowS.symm hpowT.symm⟩
  have hDcard : Nat.card D ≤ Nat.card N * Nat.card P :=
    (card_sup_le_of_le_normalizer A B hBA).trans (Nat.mul_le_mul
      (Nat.card_le_card_of_surjective a.rangeRestrict a.rangeRestrict_surjective)
      (Nat.card_le_card_of_surjective b.rangeRestrict b.rangeRestrict_surjective))
  have hJcard : Nat.card J ≤ Nat.card N * Nat.card Q := by
    rw [hQ, ← Nat.mul_assoc]
    exact (card_sup_zpowers_le_of_pow_mem D w hd hwD hpow).trans
      (Nat.mul_le_mul_right _ hDcard)
  let l := (MonoidHom.fst E E').comp J.subtype
  let r := (MonoidHom.snd E E').comp J.subtype
  let i (n : N) : J := ⟨a n, hDJ (hAD ⟨n, rfl⟩)⟩
  let j (p : P) : J := ⟨b p, hDJ (hBD ⟨p, rfl⟩)⟩
  let v : J := ⟨w, hZJ (mem_zpowers w)⟩
  have hl : Function.Surjective l := surjective_of_kernel_and_subgroup_lift S l P z hgen
    (by rintro _ ⟨n, rfl⟩; exact ⟨i n, rfl⟩)
    (fun p hp => ⟨lS ⟨p, hp⟩, ⟨j ⟨p, hp⟩, rfl⟩, hlS ⟨p, hp⟩⟩)
    ⟨yS, ⟨v, rfl⟩, hyS⟩
  have hr : Function.Surjective r := surjective_of_kernel_and_subgroup_lift T r P z hgen
    (by rintro _ ⟨n, rfl⟩; exact ⟨i n, rfl⟩)
    (fun p hp => ⟨lT ⟨p, hp⟩, ⟨j ⟨p, hp⟩, rfl⟩, hlT ⟨p, hp⟩⟩)
    ⟨yT, ⟨v, rfl⟩, hyT⟩
  have hE : Nat.card N * Nat.card Q = Nat.card E :=
    (Nat.card_prod ..).symm.trans (Nat.card_congr S.normalizedSection.coordinateEquiv)
  have hE' : Nat.card N * Nat.card Q = Nat.card E' :=
    (Nat.card_prod ..).symm.trans (Nat.card_congr T.normalizedSection.coordinateEquiv)
  let le := MulEquiv.ofBijective l (hl.bijective_of_nat_card_le (hJcard.trans_eq hE))
  let re := MulEquiv.ofBijective r (hr.bijective_of_nat_card_le (hJcard.trans_eq hE'))
  exact ⟨le.symm.trans re⟩

end Erdos1160

/-- info: 'Erdos1160.mulEquiv_of_same_normal_subgroup_lift_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mulEquiv_of_same_normal_subgroup_lift_data
