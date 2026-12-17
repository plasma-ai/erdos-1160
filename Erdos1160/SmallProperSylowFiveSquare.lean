module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.NumberTheory.Divisors
import Erdos1160.OrderOneHundredFiftySplit
import Erdos1160.TISylowOrbit

/-!
# Sylow subgroups of order twenty-five in small proper subgroups

A subgroup of order below 275 cannot contain two distinct Sylow subgroups
of the ambient group when they have order twenty-five.
If their intersection is nontrivial, its normalizer is such a subgroup.
Consequently the Sylow count must be one modulo twenty-five.
-/

@[expose] public section

namespace Erdos1160

private theorem card_lt_of_factorial_index_bound {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {k b : ℕ} (hfac : ¬ Nat.card G ∣ k.factorial)
    (hbound : Nat.card G < b * (k + 1)) (M : Subgroup G) (hM : M ≠ ⊤) : Nat.card M < b := by
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore).resolve_right fun h =>
    hM (top_le_iff.mp (h ▸ M.normalCore_le))
  have hd := card_core_quotient_dvd_factorial M
  rw [hcore, ← Subgroup.index_eq_card, Subgroup.index_bot] at hd
  have hi : k < M.index := by
    by_contra! h
    exact hfac (hd.trans (Nat.factorial_dvd_factorial h))
  by_contra! hb
  exact (Nat.not_le_of_lt hbound) ((Nat.mul_le_mul hb hi).trans_eq M.card_mul_index)

private theorem sylow_five_eq_in_small_subgroup {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] {M : Subgroup G} (hM : Nat.card M < 275) {P Q : Sylow 5 G}
    (hP : Nat.card P = 25) (hPM : (P : Subgroup G) ≤ M) (hQM : (Q : Subgroup G) ≤ M) :
    P = Q := by
  classical
  by_contra hPQ
  let P' := P.subtype hPM
  let Q' := Q.subtype hQM
  have hne : P' ≠ Q' := fun he => hPQ (Sylow.subtype_injective he)
  have hlower : 1 < Nat.card (Sylow 5 M) := by
    by_contra! h
    let : Subsingleton (Sylow 5 M) := Finite.card_le_one_iff_subsingleton.mp h
    exact hne (Subsingleton.elim _ _)
  have hP' : Nat.card P' = 25 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM).toEquiv).trans hP
  have hmul := P'.card_mul_index
  rw [hP'] at hmul
  have hindex : P'.index ≤ 10 := by omega
  have hpos : 0 < P'.index := Nat.pos_of_ne_zero P'.toSubgroup.index_ne_zero_of_finite
  have hdiv := P'.card_dvd_index
  have hupper := (Nat.le_of_dvd hpos hdiv).trans hindex
  have hm := card_sylow_modEq_one 5 M
  change Nat.card (Sylow 5 M) % 5 = 1 at hm
  have hcount : Nat.card (Sylow 5 M) = 6 := by omega
  rw [hcount] at hdiv
  have hindex6 : P'.index = 6 := by obtain ⟨k, hk⟩ := hdiv; omega
  have hM150 : Nat.card M = 150 := by rw [← hmul, hindex6]
  obtain ⟨T, hn, hT⟩ := exists_normal_twenty_five_of_card_one_hundred_fifty hM150
  let U : Sylow 5 M := Sylow.ofCard T (by rw [hT, hM150]; decide +kernel)
  let : Unique (Sylow 5 M) := U.unique_of_normal hn
  exact hne (Subsingleton.elim _ _)

private theorem sylow_five_eq_of_mem_of_small_proper_subgroups {G : Type*}
    [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 5)] (hlarge : 25 < Nat.card G)
    (hcard : ∀ P : Sylow 5 G, Nat.card P = 25)
    (hsmall : ∀ M : Subgroup G, M ≠ ⊤ → Nat.card M < 275)
    {P Q : Sylow 5 G} {x : G} (hx : x ≠ 1) (hp : x ∈ P) (hq : x ∈ Q) : P = Q := by
  let D := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let N := Subgroup.normalizer (D : Set G)
  have hP := hcard P
  have hQ := hcard Q
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hQ
  have hDP : D ≤ Subgroup.centralizer (P : Set G) :=
    inf_le_left.trans (Subgroup.le_centralizer (H := (P : Subgroup G)))
  have hDQ : D ≤ Subgroup.centralizer (Q : Set G) :=
    inf_le_right.trans (Subgroup.le_centralizer (H := (Q : Subgroup G)))
  have hPN : (P : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp hDP).trans (Subgroup.centralizer_le_normalizer _)
  have hQN : (Q : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp hDQ).trans (Subgroup.centralizer_le_normalizer _)
  have hN : N ≠ ⊤ := by
    intro he
    let : D.Normal := Subgroup.normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hd | hd
    · have hmem : x ∈ D := ⟨hp, hq⟩
      rw [hd, Subgroup.mem_bot] at hmem
      exact hx hmem
    · have hle : Nat.card D ≤ Nat.card P := Subgroup.card_le_of_le inf_le_left
      rw [hd, Subgroup.card_top, hP] at hle
      omega
  exact sylow_five_eq_in_small_subgroup (hsmall N hN) hP hPN hQN

/-- If the proper subgroups have order below 275, the Sylow subgroups of order
twenty-five intersect trivially. Their number is consequently one modulo twenty-five. -/
theorem not_isSimpleGroup_of_sylow_five_square {G : Type*} [Group G] [Finite G] {m k : ℕ}
    (hG : Nat.card G = 25 * m) (hm : ¬ 5 ∣ m) (hm1 : 1 < m)
    (hfac : ¬ 25 * m ∣ k.factorial) (hbound : 25 * m < 275 * (k + 1))
    (htest : ∀ d ∈ m.divisors, d ≡ 1 [MOD 25] → d = 1) : ¬ IsSimpleGroup G := by
  intro hs
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hinfo (S : Sylow 5 G) : Nat.card S = 25 ∧ S.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) hG hm
  have hlarge : 25 < Nat.card G := by rw [hG]; omega
  have hsmall := card_lt_of_factorial_index_bound (G := G) (k := k) (b := 275)
    (by simpa only [hG] using hfac) (by simpa only [hG] using hbound)
  have hti := card_sylow_modEq_one_of_trivial_intersections P
    (fun hx hp hq => sylow_five_eq_of_mem_of_small_proper_subgroups hlarge (fun S => (hinfo S).1)
      hsmall hx hp hq)
  rw [(hinfo P).1] at hti
  have hd : Nat.card (Sylow 5 G) ∣ m := (hinfo P).2 ▸ P.card_dvd_index
  have hc := htest _ (Nat.mem_divisors.mpr ⟨hd, by omega⟩) hti
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
  let : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hP := (hinfo P).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
  · rw [h, Subgroup.card_bot] at hP
    contradiction
  · rw [h, Subgroup.card_top] at hP
    omega

end Erdos1160
