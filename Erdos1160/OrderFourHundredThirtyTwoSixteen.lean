module

public import Erdos1160.SylowCore
import Erdos1160.OrderFourHundredThirtyTwoCore
import Erdos1160.OrderFourHundredThirtyTwoOrbit
import Mathlib.GroupTheory.IndexNormal

/-!
# An intersection of Sylow three subgroups at order four hundred thirty-two

With sixteen Sylow three subgroups, they are self-normalizing. A suborbit
of length three gives two Sylow subgroups with intersection of order nine.
Both normalize the intersection. Its normalizer has index one or four,
and either case produces a nontrivial normal three subgroup.
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem exists_order_nine_normalizer_index_one_or_four {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 432) (hcount : Nat.card (Sylow 3 G) = 16)
    (P Q : Sylow 3 G) (hQP : Q ≠ P)
    (horbit : Nat.card (orbit (P : Subgroup G) Q) = 3) :
    ∃ R : Subgroup G, Nat.card R = 9 ∧
      ((Subgroup.normalizer (R : Set G)).index = 1 ∨ (Subgroup.normalizer (R : Set G)).index = 4) := by
  have hcard (T : Sylow 3 G) : Nat.card T = 27 ∧ T.index = 16 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 16) hG (by decide)
  have hnormalizer (T : Sylow 3 G) :
      Subgroup.normalizer ((T : Subgroup G) : Set G) = (T : Subgroup G) := by
    have hi : (Subgroup.normalizer ((T : Subgroup G) : Set G)).index = 16 :=
      T.card_eq_index_normalizer.symm.trans hcount
    have h := (Subgroup.normalizer ((T : Subgroup G) : Set G)).card_mul_index
    rw [hi, hG] at h
    have hNc : Nat.card (Subgroup.normalizer ((T : Subgroup G) : Set G)) = 27 := by omega
    exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (hNc.trans (hcard T).1.symm).le).symm
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let S := stabilizer (P : Subgroup G) Q
  have hS : S = R.subgroupOf (P : Subgroup G) := by
    ext x
    rw [mem_stabilizer_iff]
    change ((x : G) • Q = Q) ↔ (x : G) ∈ R
    rw [Sylow.smul_eq_iff_mem_normalizer]
    change (x : G) ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) ↔ (x : G) ∈ R
    rw [hnormalizer Q]
    exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
  have hSindex : S.index = 3 :=
    S.index_eq_card.trans ((Nat.card_congr (orbitEquivQuotientStabilizer (P : Subgroup G) Q).symm).trans horbit)
  have hSCard : Nat.card S = 9 := by
    have h := S.card_mul_index
    rw [hSindex, (hcard P).1] at h
    omega
  have hR : Nat.card R = 9 := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show R ≤ (P : Subgroup G) from inf_le_left)).toEquiv, ← hS]
    exact hSCard
  let H := Subgroup.normalizer (R : Set G)
  have hTH (T : Sylow 3 G) (hRT : R ≤ (T : Subgroup G)) : (T : Subgroup G) ≤ H := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer hRT).mp
    apply Subgroup.normal_of_index_eq_minFac_card
    have h := (R.subgroupOf (T : Subgroup G)).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRT).toEquiv, hR, (hcard T).1] at h
    rw [(hcard T).1, show Nat.minFac 27 = 3 by decide +kernel]
    omega
  have hPH : (P : Subgroup G) ≤ H := hTH P inf_le_left
  have hQH : (Q : Subgroup G) ≤ H := hTH Q inf_le_right
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  have hnorm : Subgroup.normalizer (P' : Set H) = (P' : Subgroup H) := by
    change Subgroup.normalizer ((P : Subgroup G).subgroupOf H : Set H) =
      (P : Subgroup G).subgroupOf H
    rw [← Subgroup.subgroupOf_normalizer_eq hPH, hnormalizer P]
  have hcountH : Nat.card (Sylow 3 H) = P'.index := by
    rw [P'.card_eq_index_normalizer, hnorm]
  have hprod : P'.index * H.index = 16 :=
    (Subgroup.relIndex_mul_index hPH).trans (hcard P).2
  have hd : P'.index ∣ 16 := ⟨H.index, hprod.symm⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 16) hd
  have hm := card_sylow_modEq_one 3 H
  rw [hcountH] at hm
  change P'.index % 3 = 1 at hm
  have hn7 : P'.index ≠ 7 := fun h => (by decide : ¬ 7 ∣ 16) (h ▸ hd)
  have hn10 : P'.index ≠ 10 := fun h => (by decide : ¬ 10 ∣ 16) (h ▸ hd)
  have hn13 : P'.index ≠ 13 := fun h => (by decide : ¬ 13 ∣ 16) (h ▸ hd)
  have hcases : P'.index = 1 ∨ P'.index = 4 ∨ P'.index = 16 := by omega
  refine ⟨R, hR, ?_⟩
  rcases hcases with h | h | h
  · let : Subsingleton (Sylow 3 H) :=
      Finite.card_le_one_iff_subsingleton.mp (hcountH.trans h).le
    exact (hQP (Sylow.subtype_injective (show Q' = P' from Subsingleton.elim _ _))).elim
  · right
    rw [h] at hprod
    show H.index = 4
    omega
  · left
    rw [h] at hprod
    show H.index = 1
    omega

/-- Sixteen Sylow three subgroups at order four hundred thirty-two force a normal subgroup
of order three or nine. -/
theorem exists_normal_three_subgroup_of_card_sylow_three_eq_sixteen
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 432)
    (hcount : Nat.card (Sylow 3 G) = 16) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 3 ∨ Nat.card N = 9) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  obtain ⟨Q, hQP, horbit⟩ := exists_sylow_three_orbit_card_three P hcount
  obtain ⟨R, hR, hindex⟩ := exists_order_nine_normalizer_index_one_or_four hG hcount P Q hQP horbit
  rcases hindex with hindex | hindex
  · exact ⟨R, Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hindex), Or.inr hR⟩
  obtain ⟨N, hnorm, hp, hne⟩ := exists_normal_nontrivial_three_subgroup_of_card_nine_normalizer_index_four
    R hR hindex
  let : N.Normal := hnorm
  have hNP : N ≤ (P : Subgroup G) := hp.le_sylow_of_normal P
  have hP : Nat.card P = 27 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 3) (k := 16) hG (by decide)).1
  have hdiv : Nat.card N ∣ 3 ^ 3 := by
    have h := Subgroup.card_dvd_of_le hNP
    rw [hP] at h
    exact h
  obtain ⟨r, hr, hN⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdiv
  refine ⟨N, hnorm, ?_⟩
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact (hne (N.eq_bot_of_card_eq hN)).elim
  · exact Or.inl hN
  · exact Or.inr hN
  · have heq : N = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hNP (hP.trans hN.symm).le
    let : Unique (Sylow 3 G) := Sylow.unique_of_normal P (heq ▸ hnorm)
    have h := Nat.card_unique (α := Sylow 3 G)
    omega

/--
info: 'Erdos1160.exists_normal_three_subgroup_of_card_sylow_three_eq_sixteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_three_subgroup_of_card_sylow_three_eq_sixteen

end Erdos1160
