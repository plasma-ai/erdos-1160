module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.SolvableOrderTwoHundredForty
import all Erdos1160.SolvableOrderOneTwenty
import Mathlib.Tactic.IntervalCases

/-!
# Solvable groups of order 480

A normal elementary abelian subgroup of order at most eight forces
a normal Sylow subgroup. Order thirty-two is already a Sylow subgroup.
The remaining elementary abelian kernel has order sixteen.
-/

@[expose] public section

namespace Erdos1160

private theorem card_quotient_preimage {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (T : Subgroup (G ⧸ N)) :
    Nat.card (T.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card T := by
  let K := T.comap (QuotientGroup.mk' N)
  have hK : K.index = T.index := T.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
  have h := K.card_mul_index
  rw [hK] at h
  have he := N.card_mul_index
  rw [N.index_eq_card, ← T.card_mul_index, ← Nat.mul_assoc] at he
  have hpos : 0 < T.index := by rw [T.index_eq_card]; exact Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (h.trans he.symm)

private theorem normal_prime_of_quotient_prime {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] {p k : ℕ} (hp : p.Prime) (hN : Nat.card N = k)
    (hcop : p.Coprime k) (hcount : ∀ d : ℕ, d ∣ k → d ≡ 1 [MOD p] → d = 1)
    (T : Subgroup (G ⧸ N)) (hTnormal : T.Normal) (hT : Nat.card T = p) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p := by
  let K := T.comap (QuotientGroup.mk' N)
  let : K.Normal := hTnormal.comap _
  have hK : Nat.card K = p * k := by
    rw [card_quotient_preimage N T, hN, hT, Nat.mul_comm]
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_prime_of_unique_sylow_count hp hcop hcount hK
  let : Fact p.Prime := ⟨hp⟩
  let U : Sylow p K := default
  have hU : Nat.card U = p := by
    simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul U
      (a := 1) (k := k) (by simpa only [pow_one] using hK) (hp.coprime_iff_not_dvd.mp hcop)).1
  let S : Sylow p K := Sylow.ofCard P (hP.trans (hU.symm.trans U.card_eq_multiplicity))
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  refine ⟨P.map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP

private theorem normal_sylow_two_of_normal_order_thirty_two (G : FiniteGrp.{0})
    (hG : Nat.card G = 480) (N : Subgroup G) (hNor : N.Normal) (hN : Nat.card N = 32) :
    HasNormalSylowTwo G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Sylow.ofCard N (by rw [hN, hG]; decide +kernel)
  exact ⟨P, hNor⟩

private theorem unique_five_count_of_small_binary {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 8)
    (d : ℕ) (hd : d ∣ k) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl | rfl <;> decide
  have hdle := Nat.le_of_dvd hkpos hd
  change d % 5 = 1 % 5 at hm
  have hc : d = 1 ∨ d = 6 := by omega
  rcases hc with rfl | rfl
  · rfl
  · rcases hk with rfl | rfl | rfl <;> exact ((by decide : ¬ 6 ∣ _) hd).elim

private theorem solvable_order480_cover_of_small_binary (G : FiniteGrp.{0}) [Group.IsSolvable G]
    (hG : Nat.card G = 480) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 8) :
    HasNormalPrime 3 G ∨ HasNormalPrime 5 G ∨ HasNormalSylowTwo G := by
  have hlift {k : ℕ} (hk : Nat.card N = k) (hks : k = 2 ∨ k = 4 ∨ k = 8)
      (hfive : ∃ T : Subgroup (G ⧸ N), T.Normal ∧ Nat.card T = 5) : HasNormalPrime 5 G := by
    obtain ⟨T, hTnormal, hT⟩ := hfive
    have hcop : Nat.Coprime 5 k := by rcases hks with rfl | rfl | rfl <;> decide
    exact normal_prime_of_quotient_prime N Nat.prime_five hk hcop
      (unique_five_count_of_small_binary hks) T hTnormal hT
  rcases hN with h2 | h4 | h8
  · let Q := FiniteGrp.of (G ⧸ N)
    let : Group.IsSolvable Q := inferInstanceAs (Group.IsSolvable (G ⧸ N))
    have hQ : Nat.card Q = 240 := by
      change Nat.card (G ⧸ N) = _
      rw [← N.index_eq_card, N.index_eq_card_div, hG, h2]
    rcases solvable_order_two_hundred_forty_cover Q hQ with h3 | h5 | ⟨T, hTnormal, ⟨e⟩⟩
    · obtain ⟨T, hTnormal, hT⟩ := h3
      refine Or.inl (normal_prime_of_quotient_prime N Nat.prime_three h2 (by decide) ?_ T hTnormal hT)
      intro d hd hm
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      change d % 3 = 1 % 3 at hm
      omega
    · exact Or.inr (Or.inl (hlift h2 (Or.inl rfl) h5))
    · let K := T.comap (QuotientGroup.mk' N)
      have hT : Nat.card T = 16 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
          Nat.card_fin, Nat.card_zmod]
        decide
      have hK : Nat.card K = 32 :=
        (card_quotient_preimage N T).trans (congrArg₂ Nat.mul h2 hT)
      exact Or.inr (Or.inr (normal_sylow_two_of_normal_order_thirty_two G hG K
        (hTnormal.comap _) hK))
  · have hQ : Nat.card (G ⧸ N) = 120 := by rw [← N.index_eq_card, N.index_eq_card_div, hG, h4]
    exact Or.inr (Or.inl (hlift h4 (Or.inr (Or.inl rfl))
      (exists_normal_five_of_solvable_card_one_twenty hQ)))
  · have hQ : Nat.card (G ⧸ N) = 60 := by rw [← N.index_eq_card, N.index_eq_card_div, hG, h8]
    exact Or.inr (Or.inl (hlift h8 (Or.inr (Or.inr rfl))
      (exists_normal_five_of_solvable_card_sixty hQ)))

/-- A normal Sylow subgroup or a normal elementary abelian subgroup of order sixteen
covers every solvable group of order 480. -/
theorem solvable_order_four_hundred_eighty_cover (G : FiniteGrp.{0}) [Group.IsSolvable G]
    (hG : Nat.card G = 480) :
    HasNormalPrime 3 G ∨ HasNormalPrime 5 G ∨ HasNormalSylowTwo G ∨ HasNormalElementarySixteen G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  obtain ⟨N, p, r, hN, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := G)
  let : N.Normal := hN
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card N = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin,
      Nat.card_zmod]
  have hdvd : p ^ r ∣ 480 := by rw [← hcard, ← hG]; exact N.card_subgroup_dvd_card
  have hd : p ∣ 2 ^ 5 * (3 * 5) := (dvd_pow_self p hr.ne').trans hdvd
  rcases hp.dvd_mul.mp hd with h2 | h15
  · have he := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left hp.ne_one
    subst p
    have hle : r ≤ 5 := by
      by_contra hn
      exact (by decide : ¬ 2 ^ 6 ∣ 480) ((pow_dvd_pow 2 (by omega : 6 ≤ r)).trans hdvd)
    by_cases hsmall : r ≤ 3
    · have hNsmall : Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 8 := by
        rw [hcard]
        interval_cases r <;> decide
      rcases solvable_order480_cover_of_small_binary G hG N hNsmall with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · have hc : r = 4 ∨ r = 5 := by omega
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨N, hN, ⟨e⟩⟩))
      · exact Or.inr (Or.inr (Or.inl (normal_sylow_two_of_normal_order_thirty_two G hG N hN hcard)))
  · rcases hp.dvd_mul.mp h15 with h3 | h5
    · have he := ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one
      subst p
      have hr1 : r = 1 := by
        by_contra hn
        exact (by decide : ¬ 3 ^ 2 ∣ 480) ((pow_dvd_pow 3 (by omega : 2 ≤ r)).trans hdvd)
      exact Or.inl ⟨N, hN, hcard.trans (by rw [hr1, pow_one])⟩
    · have he := ((Nat.dvd_prime Nat.prime_five).mp h5).resolve_left hp.ne_one
      subst p
      have hr1 : r = 1 := by
        by_contra hn
        exact (by decide : ¬ 5 ^ 2 ∣ 480) ((pow_dvd_pow 5 (by omega : 2 ≤ r)).trans hdvd)
      exact Or.inr (Or.inl ⟨N, hN, hcard.trans (by rw [hr1, pow_one])⟩)

/-- info: 'Erdos1160.solvable_order_four_hundred_eighty_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solvable_order_four_hundred_eighty_cover

end Erdos1160
