module

public import Erdos1160.OrderThirty
public import Erdos1160.SharedSylowPermutationDegree
import all Erdos1160.PrimeLineCentralizer

/-!
# Common centralizers of two noncommuting elements of order five

Suppose 25 divides the group order, but neither 125 nor 11 does.
If two distinct subgroups of order five centralize both elements,
the common centralizer and the quotient of its normalizer each have
order at least 60. Hence the normalizer has order at least 3600.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.SharedFive

local instance primeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G]

private theorem min_card (h11 : ¬ 11 ∣ Nat.card G) (hn : ¬ 25 ∣ Nat.card G) (U V : Subgroup G)
    (hu : Nat.card U = 5) (hv : Nat.card V = 5) (hne : U ≠ V) :
    60 ≤ Nat.card G := by
  have hd : 5 ∣ Nat.card G := hu ▸ U.card_subgroup_dvd_card
  obtain ⟨m, hm⟩ := hd
  have hm' : ¬ 5 ∣ m := fun h => hn (hm.symm ▸ Nat.mul_dvd_mul_left 5 h)
  have size (P : Sylow 5 G) := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := m) hm hm'
  have hp : 5 = 5 ^ (Nat.card G).factorization 5 :=
    (size (default : Sylow 5 G)).1.symm.trans (Sylow.card_eq_multiplicity _)
  let P : Sylow 5 G := Sylow.ofCard U (hu.trans hp)
  let Q : Sylow 5 G := Sylow.ofCard V (hv.trans hp)
  let : Nontrivial (Sylow 5 G) := ⟨⟨P, Q, fun h => hne (congrArg Sylow.toSubgroup h)⟩⟩
  have hdiv := P.card_dvd_index
  rw [(size P).2] at hdiv
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm' (by rw [h]; exact dvd_zero _))
  by_contra! h
  have hlt : m < 12 := by omega
  have hr := Nat.le_of_dvd hm0 hdiv
  have htest : ∀ i j : Fin 12, 0 < i.val → i.val ≠ 11 → 1 < j.val → j.val ∣ i.val →
      j.val ≡ 1 [MOD 5] → i.val = 6 := by decide +kernel
  have h6 := htest ⟨m, hlt⟩ ⟨_, hr.trans_lt hlt⟩ hm0 (by
    change m ≠ 11
    intro h
    apply h11
    rw [hm, h]
    decide) Finite.one_lt_card hdiv
    (card_sylow_modEq_one 5 G)
  have h30 : Nat.card G = 30 := by change m = 6 at h6; omega
  obtain ⟨T, ht, ht'⟩ := exists_normal_five_of_card_thirty h30
  let S : Sylow 5 G := Sylow.ofCard T (ht'.trans hp)
  let : Unique (Sylow 5 G) := S.unique_of_normal ht
  exact hne (congrArg Sylow.toSubgroup (Subsingleton.elim P Q))

set_option maxHeartbeats 1200000 in
theorem common_centralizer [IsSimpleGroup G] (hG : Nat.card G < 36000)
    (h11 : ¬ 11 ∣ Nat.card G)
    (h5 : 25 ∣ Nat.card G) (h125 : ¬ 125 ∣ Nat.card G)
    (x z : G) (hx : orderOf x = 5) (hz : orderOf z = 5) (hn : ¬ Commute x z)
    (U V : Subgroup G) (hu : Nat.card U = 5) (hv : Nat.card V = 5)
    (hu' : U ≤ centralizer ({x, z} : Set G)) (hv' : V ≤ centralizer ({x, z} : Set G)) :
    U = V := by
  by_contra hne
  let H := centralizer ({x, z} : Set G)
  let N := normalizer (H : Set G)
  let D := H.subgroupOf N
  let : D.Normal := (normal_subgroupOf_iff_le_normalizer le_normalizer).mpr le_rfl
  have hD : Nat.card D = Nat.card H := Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv
  obtain ⟨R, S, hr, hs, hne'⟩ := SharedLine.quotient_pair (p := 5) x z hx hz hn H le_rfl
  have hmul : Nat.card H * Nat.card (N ⧸ D) = Nat.card N := by
    rw [← hD, ← D.index_eq_card, D.card_mul_index]
  have hH : 5 ∣ Nat.card H := hu ▸ card_dvd_of_le hu'
  have hJ : 5 ∣ Nat.card (N ⧸ D) := hr ▸ R.card_subgroup_dvd_card
  have hd : ¬ 125 ∣ Nat.card H * Nat.card (N ⧸ D) := by
    rw [hmul]
    exact fun h => h125 (h.trans N.card_subgroup_dvd_card)
  have hn11 : ¬ 11 ∣ Nat.card H * Nat.card (N ⧸ D) := by
    rw [hmul]
    exact fun h => h11 (h.trans N.card_subgroup_dvd_card)
  have hh := min_card (fun h => hn11 (dvd_mul_of_dvd_left h _))
    (fun h => hd (Nat.mul_dvd_mul h hJ)) (U.subgroupOf H) (V.subgroupOf H)
    ((Nat.card_congr (subgroupOfEquivOfLe hu').toEquiv).trans hu)
    ((Nat.card_congr (subgroupOfEquivOfLe hv').toEquiv).trans hv) (by
      intro he
      have h := congrArg (fun K : Subgroup H => K.map H.subtype) he
      exact hne ((map_subgroupOf_eq_of_le hu').symm.trans (h.trans (map_subgroupOf_eq_of_le hv'))))
  have hj := min_card (fun h => hn11 (dvd_mul_of_dvd_right h _))
    (fun h => hd (Nat.mul_dvd_mul hH h)) R S hr hs hne'
  have hN : N ≠ ⊤ := by
    intro ht
    let : H.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with h | h
    · rw [h, card_bot] at hh
      omega
    · exact hn (mem_centralizer_iff.mp (show z ∈ H by rw [h]; exact mem_top _)
        x (by simp))
  have hi : 10 ≤ N.index := by
    obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index N hN rfl
    have h := h5.trans (card_dvd_of_injective f hf)
    rw [Nat.card_perm, Nat.card_fin] at h
    exact lt_of_not_ge (fun hl => (by decide : ¬ 25 ∣ Nat.factorial 9)
      (h.trans (Nat.factorial_dvd_factorial hl)))
  have hlarge := Nat.mul_le_mul ((Nat.mul_le_mul hh hj).trans_eq hmul) hi
  rw [N.card_mul_index] at hlarge
  omega

end Erdos1160.SharedFive
