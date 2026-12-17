module

public import Erdos1160.PrimeOddPartSolvable
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Sylow two-core quotients at prime odd part
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

/-- The complement generator has order `d`, and the translation generator
has order `p`. -/
def HasPrimeQuotientGenerators (d p : ℕ) (Q : Type*) [Group Q] : Prop :=
  ∃ q : Fin 2 → Q, Subgroup.closure (Set.range q) = ⊤ ∧
    orderOf (q 0) = d ∧ orderOf (q 1) = p

/-- The ordered generating pair transports along a group isomorphism. -/
theorem HasPrimeQuotientGenerators.of_mulEquiv {d p : ℕ} {Q Q' : Type*}
    [Group Q] [Group Q'] (e : Q ≃* Q') (h : HasPrimeQuotientGenerators d p Q) :
    HasPrimeQuotientGenerators d p Q' := by
  obtain ⟨q, hq, h0, h1⟩ := h
  refine ⟨e ∘ q, ?_, (orderOf_injective e.toMonoidHom e.injective _).trans h0,
    (orderOf_injective e.toMonoidHom e.injective _).trans h1⟩
  rw [Set.range_comp]
  change Subgroup.closure (e.toMonoidHom '' Set.range q) = ⊤
  rw [← MonoidHom.map_closure, hq, Subgroup.map_top, MonoidHom.range_eq_top.2 e.surjective]

private theorem subgroup_le_of_zpowers_eq_top {G : Type*} [Group G] (H K : Subgroup G)
    (x : H) (hx : Subgroup.zpowers x = ⊤) (hm : (x : G) ∈ K) : H ≤ K := by
  intro y hy
  have hym : (⟨y, hy⟩ : H) ∈ Subgroup.zpowers x := hx.symm ▸ Subgroup.mem_top _
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hym
  have hval : (x : G) ^ j = y := congrArg Subtype.val hj
  exact hval ▸ K.zpow_mem hm j

/-- For a solvable group of odd prime part `p`, factoring out the Sylow
two-core leaves a cyclic translation group and a cyclic point stabilizer. -/
theorem prime_sylow_core_quotient_generators {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] {a p : ℕ} (P : Sylow 2 G) (hp : p.Prime) (hodd : ¬ 2 ∣ p)
    (hsolv : Group.IsSolvable G) (hG : Nat.card G = 2 ^ a * p)
    (hP : ¬ (P : Subgroup G).Normal) :
    ∃ b ≤ a, b ≠ 0 ∧ 2 ^ b ∣ p - 1 ∧ Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧
      Nat.card P.normalCore = 2 ^ (a - b) ∧
      HasPrimeQuotientGenerators (2 ^ b) p (G ⧸ P.normalCore) := by
  let H : Subgroup G := P
  let X := G ⧸ H
  let Q := G ⧸ H.normalCore
  let : Group.IsSolvable Q := (isSolvable_iff_sylow_core_quotient P).1 hsolv
  let : MulAction Q X := MulAction.compHom X (coreQuotientAction H)
  let : FaithfulSMul Q X := ⟨fun h => coreQuotientAction_injective H (Equiv.ext h)⟩
  let : IsPretransitive Q X := ⟨fun x y => by
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨QuotientGroup.mk' H.normalCore g, hg⟩⟩
  have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hodd).2
  have hcard : Nat.card X = p := H.index_eq_card.symm.trans hindex
  let x : X := QuotientGroup.mk (1 : G)
  obtain ⟨N, _, hNcard, hNcyclic, hKcyclic, hcomp, _, hdiv⟩ :=
    solvable_prime_degree_affine_split (G := Q) x hp hcard
  obtain ⟨b, hb, hQ, _⟩ := exists_card_sylow_core_quotient P hG hodd
  have hdiv' : 2 ^ b ∣ p - 1 := by
    rw [hQ, mul_comm (2 ^ b) p, Nat.mul_dvd_mul_iff_left hp.pos] at hdiv
    exact hdiv
  have hb0 : b ≠ 0 := by
    intro hzero
    have hi := P.normalCore.index_eq_card.trans hQ
    rw [hzero, pow_zero, one_mul] at hi
    have he := Subgroup.eq_of_index_dvd_index P.normalCore_le (by rw [hi, hindex])
    exact hP (he ▸ (inferInstance : P.normalCore.Normal))
  have hcore : Nat.card P.normalCore = 2 ^ (a - b) := by
    have hmul := P.normalCore.card_mul_index
    rw [P.normalCore.index_eq_card, hQ, hG, ← mul_assoc] at hmul
    have hpow := Nat.eq_of_mul_eq_mul_right hp.pos hmul
    rw [← Nat.sub_add_cancel hb, pow_add] at hpow
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hpow
  let K := stabilizer Q x
  have hKcard : Nat.card K = 2 ^ b := by
    have hmul := K.index_mul_card
    rw [index_stabilizer_of_transitive Q x, hcard, hQ, mul_comm (2 ^ b) p] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  obtain ⟨v, hv⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hNcyclic
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hKcyclic
  let q : Fin 2 → Q := ![↑u, ↑v]
  have h0 : q 0 = ↑u := rfl
  have h1 : q 1 = ↑v := rfl
  refine ⟨b, hb, hb0, hdiv', hQ, hcore, q, ?_, ?_, ?_⟩
  · have hK : K ≤ Subgroup.closure (Set.range q) :=
      subgroup_le_of_zpowers_eq_top K _ u hu (Subgroup.subset_closure ⟨0, h0⟩)
    have hN : N ≤ Subgroup.closure (Set.range q) :=
      subgroup_le_of_zpowers_eq_top N _ v hv (Subgroup.subset_closure ⟨1, h1⟩)
    exact top_unique (hcomp.sup_eq_top ▸ sup_le hN hK)
  · rw [h0, Subgroup.orderOf_coe, orderOf_eq_card_of_zpowers_eq_top hu, hKcard]
  · rw [h1, Subgroup.orderOf_coe, orderOf_eq_card_of_zpowers_eq_top hv, hNcard]

/-- At odd part five, seven, eleven or thirteen, the cyclic point stabilizer
has order two or four. -/
theorem small_prime_sylow_core_quotient_generators {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] {a p : ℕ} (P : Sylow 2 G) (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (hG : Nat.card G = 2 ^ a * p) (hP : ¬ (P : Subgroup G).Normal) :
    ∃ b ≤ a, (b = 1 ∨ b = 2) ∧ Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ∧
      Nat.card P.normalCore = 2 ^ (a - b) ∧
      HasPrimeQuotientGenerators (2 ^ b) p (G ⧸ P.normalCore) := by
  have hprime : p.Prime := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hodd : ¬ 2 ∣ p := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hsolv := isSolvable_of_card_two_pow_mul_of_small_odd_prime (Or.inr hp) hG
  obtain ⟨b, hb, hb0, hdiv, hQ, hcore, hgen⟩ :=
    prime_sylow_core_quotient_generators P hprime hodd hsolv hG hP
  have hno : ¬ 8 ∣ p - 1 := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hb2 : b ≤ 2 := by
    by_contra! hb2
    exact hno ((pow_dvd_pow 2 (show 3 ≤ b by omega)).trans hdiv)
  exact ⟨b, hb, by omega, hQ, hcore, hgen⟩

/-- At odd part seven or eleven, the cyclic point stabilizer has order two. -/
theorem small_prime_sylow_core_quotient_generators_of_seven_or_eleven
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 2)] {a p : ℕ}
    (P : Sylow 2 G) (hp : p = 7 ∨ p = 11)
    (hG : Nat.card G = 2 ^ a * p) (hP : ¬ (P : Subgroup G).Normal) :
    1 ≤ a ∧ Nat.card (G ⧸ P.normalCore) = 2 * p ∧ Nat.card P.normalCore = 2 ^ (a - 1) ∧
      HasPrimeQuotientGenerators 2 p (G ⧸ P.normalCore) := by
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hodd : ¬ 2 ∣ p := by rcases hp with rfl | rfl <;> decide
  have hs : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by omega
  have hsolv := isSolvable_of_card_two_pow_mul_of_small_odd_prime hs hG
  obtain ⟨b, hb, hb0, hdiv, hQ, hcore, hgen⟩ :=
    prime_sylow_core_quotient_generators P hprime hodd hsolv hG hP
  have hno : ¬ 4 ∣ p - 1 := by rcases hp with rfl | rfl <;> decide
  have hb1 : b = 1 := by
    by_contra h
    exact hno ((pow_dvd_pow 2 (show 2 ≤ b by omega)).trans hdiv)
  subst b
  exact ⟨hb, hQ, hcore, hgen⟩

end Erdos1160

/-- info: 'Erdos1160.small_prime_sylow_core_quotient_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.small_prime_sylow_core_quotient_generators

/-- info: 'Erdos1160.small_prime_sylow_core_quotient_generators_of_seven_or_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.small_prime_sylow_core_quotient_generators_of_seven_or_eleven
