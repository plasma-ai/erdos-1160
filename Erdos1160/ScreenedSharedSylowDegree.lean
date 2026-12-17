module

public import Erdos1160.SharedSylowPermutationDegree

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

/-- A shared subgroup of index p is normalized by two Sylow subgroups.
Its proper normalizer therefore has order at least u(p+1). -/
private theorem exists_shared_normalizer_index {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p m u v : ℕ} [Fact p.Prime] (hG : Nat.card G = n)
    (hP : ∀ T : Sylow p G, Nat.card T = u ∧ T.index = m)
    (hv : 1 < v) (hu : u < n) (hvu : v * p = u) (hmin : u.minFac = p)
    (P Q : Sylow p G) (hne : P ≠ Q) (hR : Nat.card ↥(P.toSubgroup ⊓ Q.toSubgroup) = v) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ∣ m ∧ u * (p + 1) * H.index ≤ n := by
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hle (T : Sylow p G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = v := (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hidx : U.index = (Nat.card T).minFac := by
      rw [Subgroup.index_eq_card_div,hU,(hP T).1,hmin,← hvu,Nat.mul_div_cancel_left _ (by omega)]
    exact (normal_subgroupOf_iff_le_normalizer hRT).mp (normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  have hht : H ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    change Nat.card R = v at hR
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h <;> rw [h] at hR
    · rw [card_bot] at hR
      omega
    · rw [card_top,hG] at hR
      have hp := (Fact.out : p.Prime).one_lt
      have hh : v ≤ u := hvu ▸ Nat.le_mul_of_pos_right v (by omega : 0 < p)
      omega
  let A := P.subtype hPH
  let B := Q.subtype hQH
  let : Nontrivial (Sylow p H) := ⟨⟨A,B,fun h => hne (Sylow.subtype_injective h)⟩⟩
  have hcnt : 1 < Nat.card (Sylow p H) := Finite.one_lt_card
  have hd : p ∣ Nat.card (Sylow p H) - 1 := (card_sylow_modEq_one p H).symm.dvd'
  have hp := Nat.le_of_dvd (show 0 < Nat.card (Sylow p H) - 1 by omega) hd
  have hidx := Nat.le_of_dvd (Nat.pos_of_ne_zero A.toSubgroup.index_ne_zero_of_finite) A.card_dvd_index
  have hcardA : Nat.card A = u := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  have hmul := A.card_mul_index
  rw [hcardA] at hmul
  have hcard := (Nat.mul_le_mul_left u (show p + 1 ≤ A.index by omega)).trans_eq hmul
  exact ⟨H,hht,(hP P).2 ▸ index_dvd_of_le hPH,
    (Nat.mul_le_mul_right H.index hcard).trans_eq (H.card_mul_index.trans hG)⟩

/-- Use the Sylow action itself when it has the desired degree. The other
allowed counts force an index via a shared Sylow subgroup. -/
theorem exists_faithful_action_of_screened_shared_sylow {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m n u v d : ℕ} (hp : p.Prime) (hG : Nat.card G = n)
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hu : p ^ a = u) (hv : 1 < v)
    (hvu : v * p = u) (hmin : u.minFac = p) (hlt : u < n)
    (hc : ∀ c ∈ m.divisors, 1 < c → c ≡ 1 [MOD p] → (c ≤ 32 → n ∣ c.factorial) →
      c = d ∨ ¬p ^ 2 ∣ c - 1)
    (ht : ∀ b ∈ u.divisors, b < u → b ≠ v → p ^ 2 ∣ u / b)
    (hdegree : ∀ i ∈ m.divisors, 1 < i → u * (p + 1) * i ≤ n → (i ≤ 32 → n ∣ i.factorial) → i = d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hP (P : Sylow p G) : Nat.card P = u ∧ P.index = m :=
    hu ▸ sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm
  let P : Sylow p G := default
  let N := normalizer (P : Set G)
  have hproper : N ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    have hh := (hP P).1
    change Nat.card P.toSubgroup = u at hh
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | htop
    · rw [hb,card_bot] at hh
      have h := Nat.le_mul_of_pos_right v hp.pos
      omega
    · rw [htop,card_top,hG] at hh
      omega
  have hi : N.index = Nat.card (Sylow p G) := P.card_eq_index_normalizer.symm
  have embedIndex (H : Subgroup G) (hH : H ≠ ⊤) : n ∣ H.index.factorial := by
    obtain ⟨f,hf⟩ := exists_embedding_of_simple_subgroup_index H hH rfl
    have hd := card_dvd_of_injective f hf
    rwa [Nat.card_perm,Nat.card_fin,hG] at hd
  have hmpos : m ≠ 0 := (hP P).2 ▸ P.toSubgroup.index_ne_zero_of_finite
  have hg := hc _ (Nat.mem_divisors.mpr ⟨(hP P).2 ▸ P.card_dvd_index,hmpos⟩)
    (hi ▸ N.one_lt_index_of_ne_top hproper) (card_sylow_modEq_one p G) (fun _ => hi ▸ embedIndex N hproper)
  rcases hg with he | hnot
  · exact exists_embedding_of_simple_subgroup_index N hproper (hi.trans he)
  · obtain ⟨T,V,hne,hR⟩ := exists_shared_sylow_subgroup_of_count (fun Q => (hP Q).1)
      ((hP P).1 ▸ Nat.card_pos) hnot ht
    obtain ⟨H,hH,hd,hlow⟩ := exists_shared_normalizer_index hG hP hv hlt hvu hmin T V hne hR
    exact exists_embedding_of_simple_subgroup_index H hH (hdegree _ (Nat.mem_divisors.mpr ⟨hd,hmpos⟩)
      (H.one_lt_index_of_ne_top hH) hlow (fun _ => embedIndex H hH))

end Erdos1160
