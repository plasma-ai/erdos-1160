module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Subgroup.Simple

/-! # A proper subgroup of index at most 28 from a shared ternary line -/

@[expose] public section

open Subgroup

namespace Erdos1160

def Order4032SmallIndex (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 28

theorem order4032_small_index_of_card {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 4032) (H : Subgroup G) (hH : H ≠ ⊤) (hc : 144 ≤ Nat.card H) :
    Order4032SmallIndex G := by
  refine ⟨H, hH, ?_⟩
  have h := Nat.mul_le_mul_right H.index hc
  rw [H.card_mul_index, hG] at h
  omega

theorem order4032_normalizer_proper {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hn : 1 < Nat.card H) (hp : Nat.card H < Nat.card G) :
    normalizer (H : Set G) ≠ ⊤ := by
  intro h
  let : H.Normal := normalizer_eq_top_iff.mp h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with he | he
  · rw [he, card_bot] at hn
    omega
  · rw [he, card_top] at hp
    omega

/-- If a shared line centralizes a normal four whose local centralizer has order
twelve, its normalizer or an involution centralizer gives the small action. -/
theorem order4032_small_index_of_normal_four_centralizer {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = 4032)
    (H E L : Subgroup G) (hH : Nat.card H = 72) (hE : Nat.card E = 4) (hL : Nat.card L = 3)
    (hHE : H ≤ normalizer (E : Set G)) (hLE : L ≤ centralizer (E : Set G))
    (hcomm : IsMulCommutative E) (hC : Nat.card ↥(centralizer (E : Set G) ⊓ H) = 12) :
    Order4032SmallIndex G := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M := normalizer (E : Set G)
  have hp := order4032_normalizer_proper E (by rw [hE]; decide) (by rw [hE, hG]; decide)
  by_cases hbig : 144 ≤ Nat.card M
  · exact order4032_small_index_of_card hG M hp hbig
  have hd : 72 ∣ Nat.card M := hH ▸ card_dvd_of_le hHE
  have hm : H = M := eq_of_le_of_card_ge hHE (by
    obtain ⟨k, hk⟩ := hd
    rw [hH]
    omega)
  let C := centralizer (E : Set G)
  have hCH : C ≤ H := hm.symm ▸ centralizer_le_normalizer (E : Set G)
  have hCc : Nat.card C = 12 := by
    change Nat.card ↥(C ⊓ H) = 12 at hC
    rwa [inf_of_le_left hCH] at hC
  let : IsMulCommutative E := hcomm
  have hEC : E ≤ C := E.le_centralizer
  let F := E.subgroupOf C
  have hF : Nat.card F = 4 := (Nat.card_congr (subgroupOfEquivOfLe hEC).toEquiv).trans hE
  let Q : Sylow 2 C := Sylow.ofCard F (by rw [hF, hCc]; decide +kernel)
  have hQn : Q.toSubgroup.Normal := (normal_subgroupOf_iff_le_normalizer hEC).mpr (centralizer_le_normalizer _)
  let : Q.toSubgroup.Normal := hQn
  let : Unique (Sylow 2 C) := Q.unique_of_normal hQn
  have hEp : IsPGroup 2 E := IsPGroup.of_card (n := 2) hE
  obtain ⟨T, hET⟩ := hEp.exists_le_sylow
  have hT : Nat.card T = 64 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 6) (k := 63) hG (by decide)).1
  let : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp (by rw [hT]; decide)
  let : Nontrivial (center T) := T.isPGroup'.center_nontrivial
  have h2 : 2 ∣ Nat.card (center T) := (T.isPGroup'.to_subgroup (center T)).card_eq_or_dvd.resolve_left
    (by have h := Finite.one_lt_card (α := center T); omega)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := center T) 2 h2
  let z : G := a.val.val
  have hz : orderOf z = 2 := (Subgroup.orderOf_coe a.val).trans ((Subgroup.orderOf_coe a).trans ha)
  have hTC : T.toSubgroup ≤ centralizer ({z} : Set G) := fun x hx =>
    mem_centralizer_singleton_iff.mpr (congrArg Subtype.val (mem_center_iff.mp a.property (⟨x,hx⟩ : T)))
  have hzC : z ∈ C := fun x hx => mem_centralizer_singleton_iff.mp (hTC (hET hx))
  let w : C := ⟨z,hzC⟩
  have hw : orderOf w = 2 := (Subgroup.orderOf_coe w).symm.trans hz
  have hW : IsPGroup 2 (zpowers w) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hw, pow_one])
  obtain ⟨Q', hQ'⟩ := hW.exists_le_sylow
  have hwQ : w ∈ Q.toSubgroup := (Subsingleton.elim Q' Q) ▸ hQ' (mem_zpowers w)
  have hzE : z ∈ E := hwQ
  let Z := centralizer ({z} : Set G)
  have hLZ : L ≤ Z := fun x hx => mem_centralizer_singleton_iff.mpr ((hLE hx) z hzE).symm
  have hdZ : 192 ∣ Nat.card Z := Nat.lcm_dvd (hT ▸ card_dvd_of_le hTC) (hL ▸ card_dvd_of_le hLZ)
  have hzproper : Z ≠ ⊤ := by
    intro he
    have hzc : z ∈ center G := mem_center_iff.mpr (fun x =>
      mem_centralizer_singleton_iff.mp (show x ∈ Z from he.symm ▸ mem_top x))
    have hzn : normalizer (zpowers z : Set G) = ⊤ := by
      apply top_unique
      intro x _
      apply centralizer_le_normalizer _
      rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
      exact mem_centralizer_singleton_iff.mpr (mem_center_iff.mp hzc x)
    exact order4032_normalizer_proper (zpowers z) (by rw [Nat.card_zpowers, hz]; decide)
      (by rw [Nat.card_zpowers, hz, hG]; decide) hzn
  exact order4032_small_index_of_card hG Z hzproper (le_trans (by decide) (Nat.le_of_dvd Nat.card_pos hdZ))

end Erdos1160
