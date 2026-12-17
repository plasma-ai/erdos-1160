module

public import Erdos1160.LinkedSylowNormalizerIncidence
public import Erdos1160.Order20160Reduction

import all Erdos1160.Order20160Generation
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Prime-order pairs in the remaining case

If all proper subgroups have order at most 360, every element
of order five generates the group with every element of order seven.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order20160

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem not_solvable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 20160) : ¬ Group.IsSolvable G := by
  intro hs
  let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  have hd := (Nat.dvd_prime (hG ▸ hp)).mp (by decide : 2 ∣ 20160)
  omega

theorem remaining_sylow_counts (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 20160) (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) :
    (Nat.card (Sylow 5 G) = 56 ∨ Nat.card (Sylow 5 G) = 126 ∨ Nat.card (Sylow 5 G) = 336 ∨
      Nat.card (Sylow 5 G) = 2016) ∧ (Nat.card (Sylow 7 G) = 120 ∨ Nat.card (Sylow 7 G) = 960) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hns := not_solvable hG
  let P : Sylow 5 G := default
  let Q : Sylow 7 G := default
  have h₅ (P : Sylow 5 G) := actual_incidence_conditions 5 (by decide : 2 < 20160) hG
    (by decide : 20160 = 5 * 4032) (by decide) hns P
  have h₇ (Q : Sylow 7 G) := actual_incidence_conditions 5 (by decide : 2 < 20160) hG
    (by decide : 20160 = 7 * 2880) (by decide) hns Q
  have h₅₇ := linkedSylowIncidence_of_actual (fun P => (h₅ P).1) (fun P => (h₅ P).2.1)
    Q (h₇ Q).1 (h₇ Q).2.1
  have h₇₅ := linkedSylowIncidence_of_actual (fun Q => (h₇ Q).1) (fun Q => (h₇ Q).2.1)
    P (h₅ P).1 (h₅ P).2.1
  have test : ∀ r ∈ (4032 : ℕ).divisors.filter (primeSylowIncidenceConditions 5 20160 5),
    ∀ s ∈ (2880 : ℕ).divisors.filter (primeSylowIncidenceConditions 5 20160 7),
    linkedSylowIncidence 20160 5 7 r s → linkedSylowIncidence 20160 7 5 s r →
    45 < r → 45 < s → (r = 56 ∨ r = 126 ∨ r = 336 ∨ r = 2016) ∧
      (s = 120 ∨ s = 960) := by decide +kernel
  have hc := test _ (Finset.mem_filter.mpr ⟨(h₅ P).2.2.1, (h₅ P).2.2.2⟩)
    _ (Finset.mem_filter.mpr ⟨(h₇ Q).2.2.1, (h₇ Q).2.2.2⟩) h₅₇ h₇₅
  have hi (H : Subgroup G) (hp : 1 < H.index) : 45 < H.index := by
    have hm := h H (fun ht => by rw [ht, index_top] at hp; omega)
    by_contra! he
    have hle := Nat.mul_le_mul hm he
    rw [H.card_mul_index, hG] at hle
    omega
  apply hc
  · rw [P.card_eq_index_normalizer]
    exact hi _ (P.card_eq_index_normalizer ▸ (h₅ P).2.2.2.1)
  · rw [Q.card_eq_index_normalizer]
    exact hi _ (Q.card_eq_index_normalizer ▸ (h₇ Q).2.2.2.1)

theorem remaining_generators (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 20160) (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360)
    (a b : G) (ha : orderOf a = 5) (hb : orderOf b = 7) : zpowers a ⊔ zpowers b = ⊤ := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hn : ¬ Commute a b := by
    intro hc
    let P : Sylow 7 G := Sylow.ofCard (zpowers b)
      (by rw [Nat.card_zpowers, hb, hG]; decide +kernel)
    let N := normalizer (P : Set G)
    have hmem : a ∈ N := by
      apply centralizer_le_normalizer
      apply mem_centralizer_iff.mpr
      change ∀ x ∈ zpowers b, x * a = a * x
      rintro x ⟨i, rfl⟩
      exact (hc.symm.zpow_left i).eq
    have hd : 5 ∣ Nat.card N := ha ▸ N.orderOf_dvd_natCard hmem
    have he := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hG] at he
    rcases (remaining_sylow_counts G hG h).2 with hi | hi <;> rw [hi] at he <;> omega
  by_contra hne
  let H := zpowers a ⊔ zpowers b
  have hlo := noncommuting_order hG H a b ha hb
    ((show zpowers a ≤ H from le_sup_left) (mem_zpowers _))
    ((show zpowers b ≤ H from le_sup_right) (mem_zpowers _)) hn
  exact (h H hne).not_gt (lt_of_lt_of_le (by decide) hlo)

end Erdos1160.Order20160

/-- info: 'Erdos1160.Order20160.remaining_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order20160.remaining_generators
