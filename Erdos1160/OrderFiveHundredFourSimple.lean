module

public import Erdos1160.OrderFiveHundredFourSylowEight
import Erdos1160.OrderTwoHundredFiftyTwo
import Erdos1160.SylowCore
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The thirty-six Sylow seven case at order five hundred four

A normal subgroup containing a Sylow seven subgroup would have order
252 or be the whole group. A normal subgroup of order coprime to seven
forces a normal subgroup containing seven, unless it has order 72.
In that last case a Sylow seven subgroup centralizes a Sylow three subgroup
of the normal subgroup, contradicting the normalizer order.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem sylow_seven_le_normal_of_seven_dvd_card {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 504) (P : Sylow 7 G)
    (N : Subgroup G) [N.Normal] (hN : 7 ∣ Nat.card N) : (P : Subgroup G) ≤ N := by
  let Q := P.mapSurjective (QuotientGroup.mk'_surjective N)
  have hprod := N.card_mul_index
  rw [N.index_eq_card, hG] at hprod
  have hn : ¬ 7 ∣ Nat.card (G ⧸ N) := by
    intro h
    exact (by decide : ¬ 7 * 7 ∣ 504) (hprod ▸ Nat.mul_dvd_mul hN h)
  obtain ⟨j, hj⟩ := Q.isPGroup'.exists_card_eq
  have hj0 : j = 0 := by
    by_contra h
    apply hn
    apply dvd_trans _ Q.toSubgroup.card_subgroup_dvd_card
    rw [hj]
    exact dvd_pow_self _ h
  have hbot : (Q : Subgroup (G ⧸ N)) = ⊥ :=
    Q.toSubgroup.eq_bot_of_card_eq (by simpa [hj0] using hj)
  rw [← QuotientGroup.ker_mk' N]
  exact ((P : Subgroup G).map_eq_bot_iff).mp hbot

private theorem normal_subgroup_containing_seven_eq_top_of_thirty_six_sylows
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)] (hG : Nat.card G = 504)
    (hs : Nat.card (Sylow 7 G) = 36) (N : Subgroup G) [N.Normal]
    (hN : 7 ∣ Nat.card N) : N = ⊤ := by
  classical
  let P : Sylow 7 G := default
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
  have hPN := sylow_seven_le_normal_of_seven_dvd_card hG P N hN
  let L := Subgroup.normalizer (P : Set G)
  have hLindex : L.index = 36 := P.card_eq_index_normalizer.symm.trans hs
  have hLcard : Nat.card L = 14 := by
    have h := L.card_mul_index
    rw [hLindex, hG] at h
    omega
  have htop : L ⊔ N = ⊤ := P.normalizer_sup_eq_top' hPN
  have hrel : N.relIndex L = N.index := by
    rw [← Subgroup.relIndex_sup_right L N, htop, Subgroup.relIndex_top_right]
  have hSeven : 7 ∣ Nat.card (N.subgroupOf L) := by
    have hsub : (P : Subgroup G).subgroupOf L ≤ N.subgroupOf L := fun _ hx => hPN hx
    have hc : Nat.card ((P : Subgroup G).subgroupOf L) = 7 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans hP
    exact hc ▸ Subgroup.card_dvd_of_le hsub
  have hmul := (N.subgroupOf L).card_mul_index
  change Nat.card (N.subgroupOf L) * N.relIndex L = Nat.card L at hmul
  rw [hrel, hLcard] at hmul
  have hindexle : N.index ≤ 2 := by
    have h := Nat.mul_le_mul_right N.index (Nat.le_of_dvd Nat.card_pos hSeven)
    omega
  by_contra hne
  have hindex : N.index = 2 := by
    have hpos : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hne1 : N.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
    omega
  have h252 : Nat.card N = 252 := by
    have h := N.card_mul_index
    rw [hindex, hG] at h
    omega
  obtain ⟨R, hRnormal, hR⟩ := exists_normal_seven_of_card_two_hundred_fifty_two h252
  let R' : Sylow 7 N := Sylow.ofCard R (by rw [hR, h252]; decide +kernel)
  let : R.Characteristic := R'.characteristic_of_normal hRnormal
  let T := R.map N.subtype
  have hT : Nat.card T = 7 := (Subgroup.card_map_of_injective N.subtype_injective).trans hR
  let S : Sylow 7 G := Sylow.ofCard T (by rw [hT, hG]; decide +kernel)
  have hSn : (S : Subgroup G).Normal := inferInstanceAs T.Normal
  let : Unique (Sylow 7 G) := S.unique_of_normal hSn
  have hs' : Nat.card (Sylow 7 G) = 1 := Nat.card_unique
  omega

private theorem no_normal_order_seventy_two_of_thirty_six_sylows {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 7)] (hG : Nat.card G = 504)
    (hs : Nat.card (Sylow 7 G) = 36) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 72) : False := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 7 G := default
  let act : P →* MulAut N := MulAut.conjNormal.comp (P : Subgroup G).subtype
  let : MulDistribMulAction P N := MulDistribMulAction.compHom N act
  have hsmul (p : P) (x : N) : ((p • x : N) : G) = (p : G) * x * (p : G)⁻¹ :=
    MulAut.conjNormal_apply (p : G) x
  have hSinfo (S : Sylow 3 N) : Nat.card S = 9 ∧ S.index = 8 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 8) hN (by decide)
  let R : Sylow 3 N := default
  have hsdvd : Nat.card (Sylow 3 N) ∣ 8 := (hSinfo R).2 ▸ R.card_dvd_index
  have hsnot : ¬ 7 ∣ Nat.card (Sylow 3 N) := fun h => (by decide : ¬ 7 ∣ 8) (h.trans hsdvd)
  obtain ⟨S, hS⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card (Sylow 3 N) hsnot
  have hstable (p : P) (x : N) (hx : x ∈ (S : Subgroup N)) : p • x ∈ (S : Subgroup N) := by
    rw [← MulAction.mem_fixedPoints.mp hS p, Sylow.pointwise_smul_def]
    exact Subgroup.smul_mem_pointwise_smul x p S hx
  let U : SubMulAction P N := ⟨(S : Set N), fun p _ hx => hstable p _ hx⟩
  let : MulAction P S := inferInstanceAs (MulAction P U)
  let f : S →* G := N.subtype.comp (S : Subgroup N).subtype
  let F := (Subgroup.centralizer (P : Set G)).comap f
  have hfix : (F : Set S) = MulAction.fixedPoints P S := by
    ext x
    rw [MulAction.mem_fixedPoints]
    change f x ∈ Subgroup.centralizer (P : Set G) ↔ _
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hx p
      apply Subtype.ext
      apply Subtype.ext
      change ((p • (x : N) : N) : G) = f x
      rw [hsmul]
      change (p : G) * f x * (p : G)⁻¹ = f x
      rw [hx p p.property, mul_assoc, mul_inv_cancel, mul_one]
    · intro hx p hp
      have h := congrArg (fun y : S => f y) (hx ⟨p, hp⟩)
      exact mul_inv_eq_iff_eq_mul.mp ((hsmul ⟨p, hp⟩ (x : N)).symm.trans h)
  have hF9 : Nat.card F ∣ 9 := (hSinfo S).1 ▸ F.card_subgroup_dvd_card
  have hf : Function.Injective f := N.subtype_injective.comp (S : Subgroup N).subtype_injective
  have hL : Nat.card (Subgroup.normalizer (P : Set G)) = 14 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hs, hG] at h
    omega
  have hF14 : Nat.card F ∣ 14 := by
    have hm : F.map f ≤ Subgroup.normalizer (P : Set G) :=
      (Subgroup.map_le_iff_le_comap.mpr le_rfl).trans (Subgroup.centralizer_le_normalizer _)
    rw [← Subgroup.card_map_of_injective hf, ← hL]
    exact Subgroup.card_dvd_of_le hm
  have hF1 : Nat.card F = 1 := Nat.eq_one_of_dvd_coprimes (by decide) hF9 hF14
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints S
  rw [← hfix, (hSinfo S).1] at hmod
  change 9 ≡ Nat.card F [MOD 7] at hmod
  rw [hF1] at hmod
  exact (by decide : ¬ 9 ≡ 1 [MOD 7]) hmod

/-- An order-504 group with thirty-six Sylow seven subgroups is simple. -/
theorem isSimpleGroup_of_card_sylow_seven_eq_thirty_six_order_five_hundred_four {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 7)] (hG : Nat.card G = 504)
    (hs : Nat.card (Sylow 7 G) = 36) : IsSimpleGroup G := by
  classical
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  refine ⟨fun N _ => ?_⟩
  by_cases hN : 7 ∣ Nat.card N
  · exact Or.inr (normal_subgroup_containing_seven_eq_top_of_thirty_six_sylows hG hs N hN)
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  have hNlo : 1 < Nat.card N := by
    have hpos : 0 < Nat.card N := Nat.card_pos
    have hne : Nat.card N ≠ 1 := fun h => hbot (N.eq_bot_of_card_eq h)
    omega
  let q := QuotientGroup.mk' N
  have hsurj := QuotientGroup.mk'_surjective N
  have hprod := N.card_mul_index
  rw [N.index_eq_card, hG] at hprod
  have hq7 : 7 ∣ Nat.card (G ⧸ N) :=
    (Nat.prime_seven.dvd_mul.mp (hprod.symm ▸ (by decide : 7 ∣ 504))).resolve_left hN
  obtain ⟨m, hm⟩ := hq7
  have h72 : Nat.card N * m = 72 := by
    rw [hm, ← mul_assoc, mul_comm (Nat.card N) 7, mul_assoc] at hprod
    omega
  have hmdvd : m ∣ 72 := ⟨Nat.card N, h72.symm.trans (mul_comm _ _)⟩
  let P : Sylow 7 G := default
  let Q := P.mapSurjective hsurj
  have hL : Subgroup.normalizer (P : Set G) ≤
      (Subgroup.normalizer (Q : Set (G ⧸ N))).comap q :=
    Subgroup.map_le_iff_le_comap.mp (Subgroup.le_normalizer_map q)
  have hqdvd := Subgroup.index_dvd_of_le hL
  rw [Subgroup.index_comap_of_surjective _ hsurj, ← Q.card_eq_index_normalizer,
    ← P.card_eq_index_normalizer, hs] at hqdvd
  have hQdata : Nat.card Q = 7 ∧ Q.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := m)
      (by simpa using hm) (fun h => (by decide : ¬ 7 ∣ 72) (h.trans hmdvd))
  rcases card_sylow_seven_cases_of_index_dvd_seventy_two Q (hQdata.2 ▸ hmdvd) with hc | hc | hc
  · let : Subsingleton (Sylow 7 (G ⧸ N)) := Finite.card_le_one_iff_subsingleton.mp hc.le
    let : (Q : Subgroup (G ⧸ N)).Normal := Q.normal_of_subsingleton
    let K := (Q : Subgroup (G ⧸ N)).comap q
    have hPK : (P : Subgroup G) ≤ K := Subgroup.le_comap_map q (P : Subgroup G)
    have hP : Nat.card P = 7 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
    have hK7 : 7 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le hPK
    have hKtop := normal_subgroup_containing_seven_eq_top_of_thirty_six_sylows hG hs K hK7
    have hQtop : (Q : Subgroup (G ⧸ N)) = ⊤ :=
      (Subgroup.comap_injective hsurj) (by simpa only [Subgroup.comap_top] using hKtop)
    have hQcard : Nat.card (G ⧸ N) = 7 := by
      have h := hQdata.1
      change Nat.card (Q : Subgroup (G ⧸ N)) = 7 at h
      rwa [hQtop, Subgroup.card_top] at h
    have hN72 : Nat.card N = 72 := by rw [hQcard] at hprod; omega
    exact (no_normal_order_seventy_two_of_thirty_six_sylows hG hs N hN72).elim
  · rw [hc] at hqdvd
    exact ((by decide : ¬ 8 ∣ 36) hqdvd).elim
  · have hm36 : 36 ∣ m := by rw [← hQdata.2, ← hc]; exact Q.card_dvd_index
    have hmpos : 0 < m := by by_contra h; simp [show m = 0 by omega] at h72
    have hmlo := Nat.le_of_dvd hmpos hm36
    have hmhi : m ≤ 36 := by
      have h := Nat.mul_le_mul_right m (show 2 ≤ Nat.card N by omega)
      omega
    have hq252 : Nat.card (G ⧸ N) = 252 := by rw [hm, show m = 36 by omega]
    obtain ⟨S, hSn, hS⟩ := exists_normal_seven_of_card_two_hundred_fifty_two hq252
    let T : Sylow 7 (G ⧸ N) := Sylow.ofCard S (by rw [hS, hq252]; decide +kernel)
    let : Unique (Sylow 7 (G ⧸ N)) := T.unique_of_normal hSn
    have ht : Nat.card (Sylow 7 (G ⧸ N)) = 1 := Nat.card_unique
    omega

end Erdos1160

/-- info: 'Erdos1160.isSimpleGroup_of_card_sylow_seven_eq_thirty_six_order_five_hundred_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSimpleGroup_of_card_sylow_seven_eq_thirty_six_order_five_hundred_four
