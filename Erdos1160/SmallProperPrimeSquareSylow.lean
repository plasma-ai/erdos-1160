module

public import Erdos1160.TISylowOrbit
import all Erdos1160.SmallProperSylowFiveSquare

/-!
# Prime-square Sylow subgroups in small proper subgroups
-/

@[expose] public section

namespace Erdos1160

private theorem sylow_eq_of_subgroup_card_lt_prime_square_mul_succ
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {M : Subgroup G}
    (hM : Nat.card M < p ^ 2 * (p + 1)) {P Q : Sylow p G} (hP : Nat.card P = p ^ 2)
    (hPM : P.toSubgroup ≤ M) (hQM : Q.toSubgroup ≤ M) : P = Q := by
  let R := P.subtype hPM
  have hR : Nat.card R = p ^ 2 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM).toEquiv).trans hP
  have hmul := R.card_mul_index
  rw [hR] at hmul
  have hi : R.index < p + 1 := by
    by_contra! h
    exact hM.not_ge ((Nat.mul_le_mul_left (p ^ 2) h).trans_eq hmul)
  have hcount := (Nat.le_of_dvd (Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite) R.card_dvd_index).trans (Nat.le_of_lt_succ hi)
  have hm := card_sylow_modEq_one p M
  have hp := (Fact.out : Nat.Prime p).one_lt
  change Nat.card (Sylow p M) % p = 1 % p at hm
  rw [Nat.mod_eq_of_lt hp] at hm
  have hone : Nat.card (Sylow p M) = 1 := by
    rcases lt_or_eq_of_le hcount with h | h
    · rwa [Nat.mod_eq_of_lt h] at hm
    · rw [h, Nat.mod_self] at hm
      contradiction
  let : Subsingleton (Sylow p M) := Finite.card_le_one_iff_subsingleton.mp hone.le
  exact Sylow.subtype_injective (Subsingleton.elim R (Q.subtype hQM))

/-- A prime-square Sylow subgroup forces a count of one modulo its order when
every proper subgroup has order below the first possible nonunique Sylow count. -/
theorem not_isSimpleGroup_of_small_proper_prime_square_sylow {G : Type*} [Group G] [Finite G]
    {p m k : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 2 * m) (hm : ¬ p ∣ m)
    (hm1 : 1 < m) (hfac : ¬ p ^ 2 * m ∣ k.factorial)
    (hbound : p ^ 2 * m < (p ^ 2 * (p + 1)) * (k + 1))
    (htest : ∀ d ∈ m.divisors, d ≡ 1 [MOD p ^ 2] → d = 1) : ¬ IsSimpleGroup G := by
  intro hs
  let : IsSimpleGroup G := hs
  let P : Sylow p G := default
  have hinfo (T : Sylow p G) : Nat.card T = p ^ 2 ∧ T.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul T hG hm
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hlarge : p ^ 2 < Nat.card G := by
    rw [hG]
    exact (lt_mul_iff_one_lt_right (pow_pos (Fact.out : Nat.Prime p).pos 2)).mpr hm1
  have hsmall := card_lt_of_factorial_index_bound (G := G) (k := k) (b := p ^ 2 * (p + 1))
    (hG.symm ▸ hfac) (hG.symm ▸ hbound)
  have hti {U V : Sylow p G} {x : G} (hx : x ≠ 1) (hu : x ∈ U) (hv : x ∈ V) : U = V := by
    let D := U.toSubgroup ⊓ V.toSubgroup
    let N := Subgroup.normalizer (D : Set G)
    let : IsMulCommutative U := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hinfo U).1
    let : IsMulCommutative V := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hinfo V).1
    have hU : D ≤ Subgroup.centralizer (U : Set G) :=
      inf_le_left.trans (Subgroup.le_centralizer (H := U.toSubgroup))
    have hV : D ≤ Subgroup.centralizer (V : Set G) :=
      inf_le_right.trans (Subgroup.le_centralizer (H := V.toSubgroup))
    have hN : N ≠ ⊤ := by
      intro he
      let : D.Normal := Subgroup.normalizer_eq_top_iff.mp he
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hd | hd
      · have hmem : x ∈ D := ⟨hu, hv⟩
        rw [hd, Subgroup.mem_bot] at hmem
        exact hx hmem
      · have hle : Nat.card D ≤ Nat.card U := Subgroup.card_le_of_le inf_le_left
        rw [hd, Subgroup.card_top, (hinfo U).1] at hle
        exact (not_le_of_gt hlarge) hle
    exact sylow_eq_of_subgroup_card_lt_prime_square_mul_succ (hsmall N hN) (hinfo U).1
      ((Subgroup.le_centralizer_iff.mp hU).trans (Subgroup.centralizer_le_normalizer _))
      ((Subgroup.le_centralizer_iff.mp hV).trans (Subgroup.centralizer_le_normalizer _))
  have hmod := card_sylow_modEq_one_of_trivial_intersections P (fun hx hu hv => hti hx hu hv)
  rw [(hinfo P).1] at hmod
  have hdiv : Nat.card (Sylow p G) ∣ m := (hinfo P).2 ▸ P.card_dvd_index
  have hone := htest _ (Nat.mem_divisors.mpr ⟨hdiv, by omega⟩) hmod
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hone.le
  let : P.toSubgroup.Normal := P.normal_of_subsingleton
  have hP := (hinfo P).1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with he | he
  · rw [he, Subgroup.card_bot] at hP
    have hpow : 1 < p ^ 2 := one_lt_pow₀ hp (by decide)
    omega
  · rw [he, Subgroup.card_top] at hP
    exact (ne_of_gt hlarge) hP

end Erdos1160
