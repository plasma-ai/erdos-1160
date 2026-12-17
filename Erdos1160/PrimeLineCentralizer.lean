module

public import Erdos1160.SharedSylowPermutationDegree
import Erdos1160.IndexPrimeTwoGeneratorCount

/-!
# Two common centralizing subgroups of prime order

If noncommuting elements of order `p` have two distinct common centralizing
subgroups of order `p`, then both their common centralizer and the quotient
of its normalizer have at least `p(p+1)` elements when `p³` does not divide
the group order. Conjugation gives a permutation action of small degree.
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SharedLine

variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

private theorem min_card (hn : ¬ p ^ 2 ∣ Nat.card G) (U V : Subgroup G)
    (hu : Nat.card U = p) (hv : Nat.card V = p) (hne : U ≠ V) :
    p * (p + 1) ≤ Nat.card G := by
  have hp := (Fact.out : p.Prime)
  have hd : p ∣ Nat.card G := hu ▸ U.card_subgroup_dvd_card
  obtain ⟨m, hm⟩ := hd
  have hm' : ¬ p ∣ m := fun h => hn (by rw [hm, sq]; exact Nat.mul_dvd_mul_left _ h)
  have size (P : Sylow p G) := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := m) (by simpa only [pow_one] using hm) hm'
  have he : p = p ^ (Nat.card G).factorization p := by
    simpa only [pow_one] using
      (size (default : Sylow p G)).1.symm.trans (Sylow.card_eq_multiplicity _)
  let P : Sylow p G := Sylow.ofCard U (hu.trans he)
  let Q : Sylow p G := Sylow.ofCard V (hv.trans he)
  let : Nontrivial (Sylow p G) := ⟨⟨P, Q, fun h => hne (congrArg Sylow.toSubgroup h)⟩⟩
  have hdiv := P.card_dvd_index
  rw [(size P).2] at hdiv
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm' (by rw [h]; exact dvd_zero _))
  have hr := Nat.le_of_dvd hm0 hdiv
  have hr1 := Finite.one_lt_card (α := Sylow p G)
  have hmod := card_sylow_modEq_one p G
  have hle : p + 1 ≤ Nat.card (Sylow p G) := by
    by_contra! h
    have hlt : Nat.card (Sylow p G) < p := by
      by_contra! hge
      have he : Nat.card (Sylow p G) = p := by omega
      rw [Nat.ModEq, he, Nat.mod_self, Nat.mod_eq_of_lt hp.one_lt] at hmod
      contradiction
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp.one_lt] at hmod
    omega
  rw [hm]
  exact Nat.mul_le_mul_left p (hle.trans hr)

omit [Finite G] in
private theorem quotient_pair (x z : G) (hx : orderOf x = p) (hz : orderOf z = p)
    (hn : ¬ Commute x z) (H : Subgroup G) (hc : H ≤ centralizer ({x, z} : Set G)) :
    let N := normalizer (H : Set G)
    let D := H.subgroupOf N
    letI : D.Normal := (normal_subgroupOf_iff_le_normalizer le_normalizer).mpr le_rfl
    ∃ U V : Subgroup (N ⧸ D), Nat.card U = p ∧ Nat.card V = p ∧ U ≠ V := by
  let N := normalizer (H : Set G)
  let D := H.subgroupOf N
  let : D.Normal := (normal_subgroupOf_iff_le_normalizer le_normalizer).mpr le_rfl
  let q := QuotientGroup.mk' D
  have hxc : x ∈ centralizer (H : Set G) := fun y hy =>
    (mem_centralizer_iff.mp (hc hy) x (by simp)).symm
  have hzc : z ∈ centralizer (H : Set G) := fun y hy =>
    (mem_centralizer_iff.mp (hc hy) z (by simp)).symm
  let a : N := ⟨x, centralizer_le_normalizer _ hxc⟩
  let b : N := ⟨z, centralizer_le_normalizer _ hzc⟩
  have hker : q.ker = D := QuotientGroup.ker_mk' D
  have ha : orderOf (q a) = p := by
    have hd := (orderOf_map_dvd q a).trans ((Subgroup.orderOf_coe a).symm.trans hx).dvd
    apply ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left
    intro h
    have hm := (MonoidHom.mem_ker (f := q)).mpr (orderOf_eq_one_iff.mp h)
    rw [hker] at hm
    exact hn (mem_centralizer_iff.mp hzc x hm)
  have hb : orderOf (q b) = p := by
    have hd := (orderOf_map_dvd q b).trans ((Subgroup.orderOf_coe b).symm.trans hz).dvd
    apply ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left
    intro h
    have hm := (MonoidHom.mem_ker (f := q)).mpr (orderOf_eq_one_iff.mp h)
    rw [hker] at hm
    exact hn (mem_centralizer_iff.mp hxc z hm).symm
  refine ⟨zpowers (q a), zpowers (q b), (Nat.card_zpowers _).trans ha,
    (Nat.card_zpowers _).trans hb, ?_⟩
  intro he
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (he ▸ mem_zpowers (q a) : q a ∈ zpowers (q b))
  have hm : a * (b ^ k)⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, mul_inv_cancel]
  rw [hker] at hm
  have h : Commute (x * (z ^ k)⁻¹) z :=
    mem_centralizer_iff.mp hzc (a * (b ^ k)⁻¹ : N) hm
  have h' := h.mul_left ((Commute.refl z).zpow_left k)
  rw [inv_mul_cancel_right] at h'
  exact hn h'

theorem common_centralizer [IsSimpleGroup G] {d : ℕ}
    (hd : Nat.card G ≤ (p * (p + 1)) ^ 2 * d) (hcube : ¬ p ^ 3 ∣ Nat.card G)
    (hact : ¬ ∃ f : G →* Perm (Fin d), Function.Injective f)
    (x z : G) (hx : orderOf x = p) (hz : orderOf z = p) (hn : ¬ Commute x z)
    (U V : Subgroup G) (hu : Nat.card U = p) (hv : Nat.card V = p)
    (hu' : U ≤ centralizer ({x, z} : Set G)) (hv' : V ≤ centralizer ({x, z} : Set G)) :
    U = V := by
  by_contra hne
  let H := centralizer ({x, z} : Set G)
  let N := normalizer (H : Set G)
  let D := H.subgroupOf N
  let : D.Normal := (normal_subgroupOf_iff_le_normalizer le_normalizer).mpr le_rfl
  have hD : Nat.card D = Nat.card H := Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv
  obtain ⟨R, S, hr, hs, hne'⟩ := quotient_pair x z hx hz hn H le_rfl
  have hmul : Nat.card H * Nat.card (N ⧸ D) = Nat.card N := by
    rw [← hD, ← D.index_eq_card, D.card_mul_index]
  have hH : p ∣ Nat.card H := hu ▸ card_dvd_of_le hu'
  have hJ : p ∣ Nat.card (N ⧸ D) := hr ▸ R.card_subgroup_dvd_card
  have hnot : ¬ p ^ 3 ∣ Nat.card H * Nat.card (N ⧸ D) := by
    rw [hmul]
    exact fun h => hcube (h.trans N.card_subgroup_dvd_card)
  have hh := min_card (p := p)
    (fun h => hnot (by rw [pow_succ]; exact Nat.mul_dvd_mul h hJ)) (U.subgroupOf H) (V.subgroupOf H)
    ((Nat.card_congr (subgroupOfEquivOfLe hu').toEquiv).trans hu)
    ((Nat.card_congr (subgroupOfEquivOfLe hv').toEquiv).trans hv) (by
      intro he
      have h := congrArg (fun K : Subgroup H => K.map H.subtype) he
      exact hne ((map_subgroupOf_eq_of_le hu').symm.trans (h.trans (map_subgroupOf_eq_of_le hv'))))
  have hj := min_card (p := p)
    (fun h => hnot (by rw [pow_succ']; exact Nat.mul_dvd_mul hH h)) R S hr hs hne'
  have hN : N ≠ ⊤ := by
    intro ht
    let : H.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with h | h
    · rw [h, card_bot] at hH
      exact (Fact.out : p.Prime).not_dvd_one hH
    · exact hn (mem_centralizer_iff.mp (show z ∈ H by rw [h]; exact mem_top _)
        x (by simp))
  have hi : N.index ≤ d := by
    have hp := (Fact.out : p.Prime).pos
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (p * (p + 1)) ^ 2)
    apply le_trans _ hd
    rw [sq, ← N.card_mul_index]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul hh hj).trans_eq hmul)
  exact hact (exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index _ hN rfl))

end Erdos1160.SharedLine

/-- info: 'Erdos1160.SharedLine.common_centralizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SharedLine.common_centralizer
