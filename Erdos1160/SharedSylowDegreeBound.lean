module

public import Erdos1160.IndexPrimeTwoGeneratorCount
public import Erdos1160.SharedSylowPermutationDegree

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160

/-- A small Sylow orbit or the normalizer of its shared maximal subgroup gives a faithful action. -/
theorem exists_subgroup_of_shared_sylow_bound {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m n u v D : ℕ} (hp : p.Prime) (hG : Nat.card G = n)
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hu : p ^ a = u) (hv : 1 < v)
    (hvu : v * p = u) (hmin : u.minFac = p) (hlt : u < n)
    (hs : n / (u * (p + 1)) ≤ D)
    (hc : ∀ c ∈ m.divisors, c ≡ 1 [MOD p] → p ^ 2 ∣ c - 1 → c ≤ D)
    (ht : ∀ d ∈ u.divisors, d < u → d ≠ v → p ^ 2 ∣ u / d) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ u ∣ Nat.card H ∧ H.index ≤ D := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hP (P : Sylow p G) : Nat.card P = u ∧ P.index = m := by
    simpa only [hu] using sylow_card_index_of_card_eq_prime_pow_mul P (a := a) (k := m) (hG.trans hn) hm
  let P₀ : Sylow p G := default
  by_cases hsmall : p ^ 2 ∣ Nat.card (Sylow p G) - 1
  · have hd := hc _ (Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index,
        (hP P₀).2 ▸ P₀.toSubgroup.index_ne_zero_of_finite⟩) (card_sylow_modEq_one p G) hsmall
    let N := normalizer (P₀ : Set G)
    have hh : N ≠ ⊤ := by
      intro he
      let : P₀.toSubgroup.Normal := normalizer_eq_top_iff.mp he
      have hh := (hP P₀).1
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | htop
      · rw [hb, card_bot] at hh
        have := Nat.le_mul_of_pos_right v hp.pos
        omega
      · rw [htop, card_top, hG] at hh
        omega
    exact ⟨N, hh, (hP P₀).1 ▸ card_dvd_of_le P₀.toSubgroup.le_normalizer, P₀.card_eq_index_normalizer ▸ hd⟩
  obtain ⟨P, Q, hne, hR⟩ := exists_shared_sylow_subgroup_of_count (fun P => (hP P).1)
    ((hP P₀).1 ▸ Nat.card_pos) hsmall ht
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hle (T : Sylow p G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = v := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hidx : U.index = (Nat.card T).minFac := by
      rw [Subgroup.index_eq_card_div, hU, (hP T).1, hmin, ← hvu, Nat.mul_div_cancel_left _ (by omega)]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hRT).mp (Subgroup.normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  have hHt : H ≠ ⊤ := by
    intro he
    let : R.Normal := Subgroup.normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with hb | ht
    · change Nat.card R = v at hR
      rw [hb, Subgroup.card_bot] at hR
      omega
    · change Nat.card R = v at hR
      rw [ht, Subgroup.card_top, hG] at hR
      have hpos := hp.pos
      have h := Nat.le_mul_of_pos_right v hpos
      omega
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  let : Nontrivial (Sylow p H) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have hlo : 1 < Nat.card (Sylow p H) := Finite.one_lt_card
  have hpcount : p + 1 ≤ Nat.card (Sylow p H) := by
    have hh := card_sylow_modEq_one p H
    have dvd : p ∣ Nat.card (Sylow p H) - 1 := hh.symm.dvd'
    have h := Nat.le_of_dvd (show 0 < Nat.card (Sylow p H) - 1 by omega) dvd
    omega
  have hP' : Nat.card P' = u := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  have hlow := hpcount.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero P'.toSubgroup.index_ne_zero_of_finite) P'.card_dvd_index)
  have hmul := P'.card_mul_index
  rw [hP'] at hmul
  have hcard := (Nat.mul_le_mul_left u hlow).trans_eq hmul
  have hmul := (Nat.mul_le_mul_right H.index hcard).trans_eq (H.card_mul_index.trans hG)
  have hpos : 0 < u * (p + 1) := Nat.mul_pos ((hP P₀).1 ▸ Nat.card_pos) (by omega)
  have hi := (Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_comm H.index _).trans_le hmul)
  exact ⟨H, hHt, (hP P).1 ▸ card_dvd_of_le hPH, hi.trans hs⟩

theorem exists_faithful_action_of_shared_sylow_bound {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m n u v D : ℕ} (hp : p.Prime) (hG : Nat.card G = n)
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hu : p ^ a = u) (hv : 1 < v)
    (hvu : v * p = u) (hmin : u.minFac = p) (hlt : u < n)
    (hs : n / (u * (p + 1)) ≤ D)
    (hc : ∀ c ∈ m.divisors, c ≡ 1 [MOD p] → p ^ 2 ∣ c - 1 → c ≤ D)
    (ht : ∀ d ∈ u.divisors, d < u → d ≠ v → p ^ 2 ∣ u / d) :
    ∃ f : G →* Perm (Fin D), Function.Injective f := by
  obtain ⟨H, hH, _, hi⟩ := exists_subgroup_of_shared_sylow_bound hp hG hn hm hu hv hvu hmin hlt hs hc ht
  exact exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index H hH rfl)

end Erdos1160
