module

public import Erdos1160.Order6720Primary
public import Erdos1160.Order6720SecondMoment
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.SylowTwoOrbit
import all Erdos1160.SmallProperSylowFiveSquare

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order6720

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

private theorem shared_half (hg : Nat.card G = 6720) (hn : Nat.card (Sylow 2 G) = 105) :
    ∃ P Q : Sylow 2 G, P ≠ Q ∧ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 32 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow 2 G) := Fintype.ofFinite _
  let E : Set G := {x | orderOf x ∣ 64}
  let U := E.toFinset.erase 1
  let S (P : Sylow 2 G) := (P : Set G).toFinset.erase 1
  have hp (P : Sylow 2 G) : Nat.card P = 64 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 105) hg (by decide)).1
  have he : E.ncard ≤ 256 := (primary_elements hg).1
  have hU : U.card ≤ 255 := by
    have h1 : (1 : G) ∈ E := by change orderOf (1:G) ∣ 64; simp
    dsimp only [U]
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr h1), ← Set.ncard_eq_toFinset_card']
    omega
  have hS (P : Sylow 2 G) : (S P).card = 63 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (show (1:G) ∈ (P : Set G) from P.one_mem)), ← Set.ncard_eq_toFinset_card']
    change Nat.card P - 1 = 63
    rw [hp]
  have hsub (P : Sylow 2 G) : S P ⊆ U := by
    intro x hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    apply Finset.mem_erase.mpr ⟨hne,Set.mem_toFinset.mpr ?_⟩
    change orderOf x ∣ 64
    exact (hp P) ▸ (P.toSubgroup.orderOf_dvd_natCard (Set.mem_toFinset.mp hm))
  obtain ⟨P,Q,hne,hh⟩ := exists_large_intersection U S (Nat.card_eq_fintype_card.symm.trans hn) hU hsub hS
  let R := P.toSubgroup ⊓ Q.toSubgroup
  have hinter : S P ∩ S Q = (R : Set G).toFinset.erase 1 := by
    ext x
    simp [S,R, and_left_comm, and_comm]
  rw [hinter,Finset.card_erase_of_mem (Set.mem_toFinset.mpr R.one_mem),← Set.ncard_eq_toFinset_card'] at hh
  change 15 < Nat.card R - 1 at hh
  have hRP : R ≤ P.toSubgroup := inf_le_left
  have hRQ : R ≤ Q.toSubgroup := inf_le_right
  have hd := card_dvd_of_le hRP
  rw [show Nat.card P.toSubgroup = 64 from hp P] at hd
  have hlt : Nat.card R ≠ 64 := by
    intro h
    have hP := eq_of_le_of_card_ge hRP (by rw [hp,h])
    have hQ := eq_of_le_of_card_ge hRQ (by rw [hp,h])
    exact hne (Sylow.ext (hP.symm.trans hQ))
  have ht : ∀ a ∈ (64:ℕ).divisors, 16 < a → a ≠ 64 → a = 32 := by decide +kernel
  exact ⟨P,Q,hne,ht (Nat.card R) (Nat.mem_divisors.mpr ⟨hd,by decide⟩) (by omega) hlt⟩

theorem exists_small_index (hg : Nat.card G = 6720) :
    ∃ H : Subgroup G, H.index ∈ [15,21,35].toFinset := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp (P : Sylow 2 G) := sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 105) hg (by decide)
  have proper {R : Subgroup G} (hr : 1 < Nat.card R) (hrg : Nat.card R < 6720) :
      normalizer (R : Set G) ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
    · rw [h,card_bot] at hr; omega
    · rw [h,card_top,hg] at hrg; omega
  have small (N : Subgroup G) (hn : N ≠ ⊤) (hd : N.index ∣ 105) :
      N.index ∈ [15,21,35].toFinset ∨ N.index = 105 := by
    obtain ⟨u,hu⟩ := exists_embedding_of_simple_subgroup_index N hn rfl
    have hcard := Subgroup.card_dvd_of_injective u hu
    rw [hg,Nat.card_perm,Nat.card_fin] at hcard
    have hlt : 7 < N.index := by
      by_contra! he
      exact (by decide : ¬6720 ∣ (7 : ℕ).factorial) (hcard.trans (Nat.factorial_dvd_factorial he))
    have ht : ∀ i ∈ (105:ℕ).divisors, 7 < i → i ∈ [15,21,35].toFinset ∨ i = 105 := by decide +kernel
    exact ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hlt
  let P₀ : Sylow 2 G := default
  have hN := proper (R := P₀) (by rw [(hp P₀).1]; decide) (by rw [(hp P₀).1]; decide)
  rcases small _ hN (P₀.card_eq_index_normalizer ▸ (hp P₀).2 ▸ P₀.card_dvd_index) with h | h
  · exact ⟨_,h⟩
  obtain ⟨P,Q,hne,hR⟩ := shared_half hg (P₀.card_eq_index_normalizer.trans h)
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let N := normalizer (R : Set G)
  have hRP : R ≤ P.toSubgroup := inf_le_left
  have hRQ : R ≤ Q.toSubgroup := inf_le_right
  have hrel (A : Sylow 2 G) (ha : R ≤ A.toSubgroup) : R.relIndex A.toSubgroup = 2 := by
    have hh := (R.subgroupOf A.toSubgroup).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe ha).toEquiv,hR,(hp A).1] at hh
    change (R.subgroupOf A.toSubgroup).index = 2
    omega
  have hPN : P.toSubgroup ≤ N := (normal_subgroupOf_iff_le_normalizer hRP).mp (normal_of_index_eq_two (hrel P hRP))
  have hQN : Q.toSubgroup ≤ N := (normal_subgroupOf_iff_le_normalizer hRQ).mp (normal_of_index_eq_two (hrel Q hRQ))
  have hf := small N (proper (by rw [hR]; decide)
    (by rw [hR]; decide)) ((hp P).2 ▸ index_dvd_of_le hPN)
  refine ⟨N,hf.resolve_right ?_⟩
  intro he
  have heq : P.toSubgroup = N := eq_of_index_dvd_index hPN (by rw [(hp P).2,he])
  exact hne (Sylow.ext (Q.is_maximal' P.isPGroup' (heq.symm ▸ hQN)))

end Erdos1160.Order6720
