module

public import Erdos1160.KleinSection
public import Erdos1160.PrimeCycleCentralizerBudget
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.UniquePrime
import Mathlib.Tactic.IntervalCases

/-!
# An involution centralizer at order 29700

An odd complement of order 135 has a unique subgroup of order five.
Its normalizer contains both the involution centralizer and a Sylow
five-subgroup. This would give an action on eleven points, where the
centralizer of a permutation of order five is too small.
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Klein

local instance kleinNormalizerPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type} [Group G] [Fintype G]

private theorem no_eleven_point_normalizer [IsSimpleGroup G] (R : Subgroup G)
    (hr : Nat.card R = 5) (hn : Nat.card (normalizer (R : Set G)) = 2700)
    (hi : (normalizer (R : Set G)).index = 11) : False := by
  classical
  have hne : normalizer (R : Set G) ≠ ⊤ := by
    intro ht
    rw [ht, index_top] at hi
    contradiction
  obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index _ hne hi
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := R) 5 (by rw [hr])
  let s := f a.val
  have hs : orderOf s = 5 := (orderOf_injective f hf a.val).trans
    ((Subgroup.orderOf_coe a).trans ha)
  obtain ⟨k, hk, hc⟩ := nat_card_centralizer_of_prime_order s hs
  rw [Nat.card_fin] at hk
  have hd : Nat.card (centralizer (R : Set G)) ∣
      Nat.card (centralizer ({s} : Set (Perm (Fin 11)))) := by
    have hle : (centralizer (R : Set G)).map f ≤ centralizer ({s} : Set (Perm (Fin 11))) := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_centralizer_singleton_iff.mpr (by
        unfold s
        rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hx a.val a.property])
    have h := card_dvd_of_le hle
    rwa [card_map_of_injective hf] at h
  let : IsCyclic R := isCyclic_of_prime_card hr
  let φ := R.normalizerMonoidHom
  have hker : Nat.card φ.ker = Nat.card (centralizer (R : Set G)) := by
    rw [show φ.ker = _ from R.normalizerMonoidHom_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (R : Set G))).toEquiv
  have hau : Nat.card (MulAut R) = 4 := by rw [IsCyclic.card_mulAut, hr]; decide
  have hdiv : 2700 ∣ Nat.card (centralizer ({s} : Set (Perm (Fin 11)))) * 4 := by
    rw [← hn, ← Subgroup.card_ker_mul_card_range φ, hker, ← hau]
    exact Nat.mul_dvd_mul hd φ.range.card_subgroup_dvd_card
  rw [hc, show Nat.card (Function.fixedPoints s) = 11 - k * 5 by omega] at hdiv
  have hpos : 0 < k := by
    by_contra! h
    have hu : Function.fixedPoints s = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
      rw [Set.ncard_univ, Nat.card_fin, ← Nat.card_coe_set_eq]
      omega
    have hs' : s = 1 := by
      apply Equiv.ext
      intro i
      exact (show i ∈ Function.fixedPoints s by rw [hu]; exact Set.mem_univ _)
    rw [hs', orderOf_one] at hs
    contradiction
  have hk' : k ≤ 2 := by omega
  interval_cases k <;> revert hdiv <;> decide

theorem Section.not_135 [IsSimpleGroup G] {P : Sylow 2 G} {t : G} {K : Subgroup G} {h : ℕ}
    (S : Section P t K h) (hG : Nat.card G = 29700) : Nat.card K ≠ 135 := by
  classical
  intro hk
  let C := centralizer ({t} : Set G)
  have hc : Nat.card C = 540 := by rw [show Nat.card C = _ from S.centralizer_card, hk]
  have hstable (g : G) (hg : g ∈ C) (x : G) (hx : x ∈ K) (ho : orderOf x = 5) :
      g * x * g⁻¹ ∈ K := by
    change MulAut.conj g x ∈ K
    rw [S.complement, (MulAut.conj g).orderOf_eq, ho]
    exact ⟨C.mul_mem (C.mul_mem hg ((S.complement _).mp hx).1) (C.inv_mem hg), by decide⟩
  obtain ⟨R, hr, hle⟩ := UniquePrime.normalized_subgroup (p := 5) (a := 27)
    C K hk (by decide) (by decide) hstable
  let N := normalizer (R : Set G)
  have hd : 540 ∣ Nat.card N := hc ▸ card_dvd_of_le hle
  have hp : Nat.card R = 5 ^ 1 := hr
  obtain ⟨T, hT⟩ := (IsPGroup.of_card hp).exists_le_sylow
  have hT' : Nat.card T = 5 ^ 2 := (sylow_card_index_of_card_eq_prime_pow_mul T
    (a := 2) (k := 1188) hG (by decide)).1
  let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hT'
  have hd' : 25 ∣ Nat.card N := by
    have hle' : T.toSubgroup ≤ N := (le_centralizer T.toSubgroup).trans
      ((centralizer_le hT).trans (centralizer_le_normalizer _))
    change 5 ^ 2 ∣ Nat.card N
    rw [← hT']
    exact card_dvd_of_le hle'
  have hne : N ≠ ⊤ := by
    intro he
    let : R.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with rfl | rfl
    · simp at hr
    · rw [card_top, hG] at hr
      contradiction
  have hi : 1 < N.index := one_lt_index_of_ne_top hne
  have hi' : N.index ∣ 11 := by
    have hfull : 2700 ∣ Nat.card N := Nat.lcm_dvd hd hd'
    obtain ⟨j, hj⟩ := hfull
    refine ⟨j, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2700) ?_⟩
    rw [mul_comm N.index, ← mul_assoc, ← hj, card_mul_index, hG]
  have hidx := ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp hi').resolve_left hi.ne'
  have hn := N.card_mul_index
  rw [hidx, hG] at hn
  exact no_eleven_point_normalizer R hr (show Nat.card N = 2700 by omega) hidx

end Erdos1160.Klein
