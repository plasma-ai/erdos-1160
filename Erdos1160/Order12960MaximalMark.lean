module

public import Erdos1160.Order12960SmallAction
public import Erdos1160.SharedSylowDegreeBound

/-! # A maximal stabilizer for the remaining simple groups of order 12960 -/

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160.Order12960

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem exists_index_forty_marker (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 12960)
    (hsmall : ¬ HasSmallAction G) :
    ∃ H R : Subgroup G, IsCoatom H ∧ Nat.card H = 324 ∧ Nat.card R = 27 ∧
      normalizer (R : Set G) = H ∧ Nat.card (Sylow 3 H) = 4 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlower (U : Subgroup G) (hU : U ≠ ⊤) : 20 < U.index := by
    by_contra! hi
    exact hsmall ⟨inferInstance,
      exists_embedding_perm_of_le hi (exists_embedding_of_simple_subgroup_index U hU rfl)⟩
  have hP (P : Sylow 3 G) : Nat.card P = 81 ∧ P.index = 160 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 160) hG (by decide)
  have hproper (R : Subgroup G) (lo : 1 < Nat.card R) (hi : Nat.card R < 12960) :
      normalizer (R : Set G) ≠ ⊤ := by
    intro ht
    let : R.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with he | he
    · simp [he] at lo
    · simp [he, hG] at hi
  let P₀ : Sylow 3 G := default
  have hcount : ¬ 3 ^ 2 ∣ Nat.card (Sylow 3 G) - 1 := by
    intro h
    have test : ∀ r ∈ (160 : ℕ).divisors, r ≡ 1 [MOD 3] → 3 ^ 2 ∣ r - 1 → r ≤ 20 := by decide +kernel
    have hc := test _ (Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index, by decide⟩)
      (card_sylow_modEq_one 3 G) h
    have hh := hlower (normalizer (P₀ : Set G))
      (hproper P₀.toSubgroup (by rw [(hP P₀).1]; decide) (by rw [(hP P₀).1]; decide))
    rw [← P₀.card_eq_index_normalizer] at hh
    exact (not_le_of_gt hh) hc
  obtain ⟨P, Q, hne, hR⟩ := exists_shared_sylow_subgroup_of_count (fun P => (hP P).1)
    ((hP P₀).1 ▸ Nat.card_pos) hcount
    (by decide +kernel : ∀ d ∈ (81 : ℕ).divisors, d < 81 → d ≠ 27 → 3 ^ 2 ∣ 81 / d)
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  change Nat.card R = 27 at hR
  have hH : H ≠ ⊤ := hproper R (by rw [hR]; decide) (by rw [hR]; decide)
  have hle (T : Sylow 3 G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = 27 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hidx : U.index = (Nat.card T).minFac := by
      rw [index_eq_card_div, hU, (hP T).1]
      decide +kernel
    exact (normal_subgroupOf_iff_le_normalizer hRT).mp (normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  let : Nontrivial (Sylow 3 H) := ⟨⟨P', Q', fun he => hne (Sylow.subtype_injective he)⟩⟩
  have hnontriv : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card
  have hP' : Nat.card P' = 81 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  have hprod := P'.toSubgroup.card_mul_index
  rw [hP'] at hprod
  have hmul : P'.index * H.index = 160 := by
    have he := H.card_mul_index
    rw [← hprod, hG, Nat.mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 81) he
  have hidx : P'.index < 8 := by
    by_contra! h
    have he := Nat.mul_le_mul h (show 21 ≤ H.index from hlower H hH)
    rw [hmul] at he
    exact (by decide : ¬ 8 * 21 ≤ 160) he
  have test : ∀ k ∈ (160 : ℕ).divisors, k < 8 →
      ∀ r ∈ k.divisors, 1 < r → r ≡ 1 [MOD 3] → k = 4 ∧ r = 4 := by decide +kernel
  obtain ⟨hindex, hSylow⟩ := test _ (Nat.mem_divisors.mpr ⟨⟨H.index, hmul.symm⟩, by decide⟩) hidx _
    (Nat.mem_divisors.mpr ⟨P'.card_dvd_index, P'.toSubgroup.index_ne_zero_of_finite⟩)
    hnontriv (card_sylow_modEq_one 3 H)
  have hsize : Nat.card H = 324 := by simpa only [hindex] using hprod.symm
  have hindexH : H.index = 40 := by rw [hindex] at hmul; omega
  refine ⟨H, R, ⟨hH, ?_⟩, hsize, hR, rfl, hSylow⟩
  intro M hlt
  by_contra hM
  have hd : M.index ∣ 40 := hindexH ▸ index_dvd_of_le hlt.le
  have test : ∀ d ∈ (40 : ℕ).divisors, 20 < d → d = 40 := by decide +kernel
  have hi := test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (hlower M hM)
  have hcard := M.card_mul_index
  rw [hi, hG] at hcard
  exact hlt.ne (eq_of_le_of_card_ge hlt.le (by omega))

end Erdos1160.Order12960

/-- info: 'Erdos1160.Order12960.exists_index_forty_marker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12960.exists_index_forty_marker
