module

public import Erdos1160.KleinPrimeRank
public import Erdos1160.KleinSearch

/-!
# Centralizers on the involution section

For a Sylow subgroup of prime order, its centralizer has even order
exactly when the prime divides the centralizer order of an involution.
A nontrivial complement of odd prime order also restricts the degrees
in the section when the normalizer has even order.
-/

@[expose] public section

open Subgroup Finset Erdos1160.CharacterRows

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] {p : ℕ} [Fact p.Prime]
variable {P : Sylow 2 G} {t : G} {K : Subgroup G} {h : ℕ}

omit [IsSimpleGroup G] in
theorem Section.centralizer_even (S : Section P t K h) (Q : Sylow p G) (hQ : Nat.card Q = p) :
    2 ∣ Nat.card (centralizer (Q : Set G)) ↔ p ∣ 4 * Nat.card K := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← S.centralizer_card]
  constructor
  · intro hd
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (Q : Set G)) 2 hd
    have ho : orderOf z.val = 2 := (orderOf_coe z).trans hz
    rw [card_centralizer_eq_of_isConj (S.fusion t z.val S.order ho)]
    apply hQ.symm.dvd.trans
    exact card_dvd_of_le
      (show Q.toSubgroup ≤ centralizer ({z.val} : Set G) from
        fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp z.property x hx))
  · intro hd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({t} : Set G)) p hd
    let R := zpowers y.val
    have hR : Nat.card R = p := (Nat.card_zpowers _).trans ((orderOf_coe y).trans hy)
    let T := Sylow.ofCard R (hR.trans (hQ.symm.trans Q.card_eq_multiplicity))
    have ht : t ∈ centralizer (T : Set G) := by
      change t ∈ centralizer (zpowers y.val : Set G)
      rw [zpowers_eq_closure, centralizer_closure]
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp y.property).symm
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G T Q
    have hc : MulAut.conj g t ∈ centralizer (Q : Set G) := by
      rw [← hg]
      exact map_centralizer_le_centralizer_image (T : Set G) (MulAut.conj g).toMonoidHom
        ⟨t, ht, rfl⟩
    simpa only [(MulAut.conj g).orderOf_eq, S.order] using
      (centralizer (Q : Set G)).orderOf_dvd_natCard hc

theorem Section.degree_gt_prime (S : Section P t K h) (hns : ¬ Group.IsSolvable G)
    (Q : Sylow p G) (hQ : Nat.card Q = p) (hN₂ : 2 ∣ Nat.card (normalizer (Q : Set G)))
    {c : ℕ} (hC : Nat.card (centralizer (Q : Set G)) = p * c) (hc : c.Prime) (hc₂ : ¬ 2 ∣ c)
    (χ : Irr G) (hne : χ ≠ Irr.one) (hpos : 0 < fixedRank χ K.subtype)
    (ho : ¬ 2 ∣ χ.degreeNat) : p < χ.degreeNat := by
  classical
  by_contra! hsmall
  have hp := (Fact.out : p.Prime)
  obtain ⟨R, hR, hr, hcop, hn⟩ := prime_centralizer_complement Q.toSubgroup hQ Q.not_dvd_index
  let : Fintype R := Fintype.ofFinite _
  have hr' : Nat.card R = c := Nat.eq_of_mul_eq_mul_left hp.pos (hr.symm.trans hC)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (Q : Set G)) 2 hN₂
  have hym : y.val ∈ normalizer (R : Set G) := by
    refine mem_normalizer_iff.mpr fun x => ⟨hn _ y.property x, fun hx => ?_⟩
    have hz := hn y.val⁻¹ (inv_mem y.property) _ hx
    simpa [mul_assoc] using hz
  have hpos' := S.prime_rank R (hr' ▸ hc) (hr' ▸ hc₂)
    ((Subgroup.orderOf_coe y).trans hy) hym χ ho hpos
  have hlt : fixedRank χ R.subtype < χ.degreeNat := by
    apply lt_of_le_of_ne (fixedRank_le _ _)
    intro he
    rw [fixedRank_eq χ hns hne R he, card_bot] at hr'
    exact hc.one_lt.ne hr'
  have hnd : ¬ p ∣ fixedRank χ R.subtype :=
    fun h => (Nat.le_of_dvd hpos' h).not_gt (hlt.trans_le hsmall)
  have hA : ∑ z : R, χ z.val = (Nat.card R : ℂ) * fixedRank χ R.subtype := by
    rw [← fixedRank_sum, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    rfl
  obtain ⟨u, hu⟩ := (show p ∣ Nat.card (normalizer (Q : Set G)) from
    hQ.symm.dvd.trans (card_dvd_of_le
      (show Q.toSubgroup ≤ normalizer (Q : Set G) from le_normalizer)))
  have hG : Nat.card G = p * u * Nat.card (Sylow p G) := by
    rw [← hu, Q.card_eq_index_normalizer, card_mul_index]
  have hpu : ¬ p ∣ u := by
    have hi := Q.card_mul_index
    rw [hQ, hG, mul_assoc] at hi
    exact fun h => Q.not_dvd_index ((Nat.eq_of_mul_eq_mul_left hp.pos hi).symm ▸
      dvd_mul_of_dvd_left h _)
  have hdeg := (fixed_degree_constraints hns Q.toSubgroup R hQ hR hn hu hG
    (card_sylow_modEq_one p G) hpu hcop χ hne hnd hA).2 (hr' ▸ hc.one_lt.ne')
  have := hp.pos
  omega

end Erdos1160.Klein

/-- info: 'Erdos1160.Klein.Section.degree_gt_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Klein.Section.degree_gt_prime
