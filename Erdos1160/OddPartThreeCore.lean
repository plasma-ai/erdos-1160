module

public import Erdos1160.SylowCore
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos1160

/-- The normal core of a subgroup of index three has index three or six. -/
theorem index_three_core_cases {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.index = 3) : H.normalCore.index = 3 ∨ H.normalCore.index = 6 := by
  have hdiv := card_core_quotient_dvd_factorial H
  rw [← H.normalCore.index_eq_card, hH] at hdiv
  have hupper : H.normalCore.index ≤ 6 := Nat.le_of_dvd (by decide) hdiv
  have hlower : 3 ∣ H.normalCore.index := hH ▸ Subgroup.index_dvd_of_le H.normalCore_le
  have hne := H.normalCore.index_ne_zero_of_finite
  omega

/-- An index-three subgroup is normal exactly when its normal core has index three. -/
theorem normal_iff_index_three_core {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.index = 3) : H.Normal ↔ H.normalCore.index = 3 := by
  constructor
  · intro hn
    let := hn
    rwa [H.normalCore_eq_self]
  · intro hn
    have heq := Subgroup.eq_of_index_dvd_index H.normalCore_le (by rw [hn, hH])
    exact heq ▸ inferInstanceAs H.normalCore.Normal

/-- The action on three cosets of a nonnormal subgroup has image the full symmetric group. -/
noncomputable def quotient_core_mulEquiv_perm_three {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : H.index = 3) (hn : ¬ H.Normal) :
    (G ⧸ H.normalCore) ≃* Equiv.Perm (Fin 3) := by
  let φ := MulAction.toPermHom G (G ⧸ H)
  have hi := (index_three_core_cases H hH).resolve_left (mt (normal_iff_index_three_core H hH).2 hn)
  have hcoset : Nat.card (G ⧸ H) = 3 := H.index_eq_card.symm.trans hH
  have hrange : Nat.card φ.range = 6 := by rw [← Subgroup.index_ker φ, ← H.normalCore_eq_ker, hi]
  have htop : φ.range = ⊤ := by
    apply Subgroup.eq_of_le_of_card_ge le_top
    rw [Subgroup.card_top, Nat.card_perm, hcoset, hrange]
    decide
  let e : G ⧸ H ≃ Fin 3 := (Finite.equivFin (G ⧸ H)).trans (finCongr hcoset)
  exact (QuotientGroup.quotientMulEquivOfEq H.normalCore_eq_ker).trans
    ((QuotientGroup.quotientKerEquivOfSurjective φ (MonoidHom.range_eq_top.mp htop)).trans e.permCongrHom)

theorem sylow_two_order_and_index_of_card_three_mul {G : Type*} [Group G] [Finite G]
    {a : ℕ} [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hG : Nat.card G = 3 * 2 ^ a) :
    Nat.card P = 2 ^ a ∧ (P : Subgroup G).index = 3 :=
  sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans (mul_comm _ _)) (by decide)

open SemidirectProduct in
/-- A group of order `3 * 2^a` with a normal Sylow two-subgroup splits over that subgroup. -/
theorem odd_part_three_split_of_normal_sylow_two {G : Type*} [Group G] [Finite G] {a : ℕ}
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hG : Nat.card G = 3 * 2 ^ a) (hn : (P : Subgroup G).Normal) :
    ∃ φ : Multiplicative (ZMod 3) →* MulAut P, Nonempty (G ≃* P ⋊[φ] Multiplicative (ZMod 3)) := by
  let H := (P : Subgroup G)
  let : H.Normal := hn
  obtain ⟨hp, hi⟩ := sylow_two_order_and_index_of_card_three_mul P hG
  have hcop : Nat.Coprime (Nat.card H) H.index := by
    rw [hi, hp]
    exact (show Nat.Coprime 2 3 by decide).pow_left _
  obtain ⟨K, hk⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hkcard : Nat.card K = 3 := hk.symm.index_eq_card.symm.trans hi
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e : K ≃* Multiplicative (ZMod 3) := mulEquivOfPrimeCardEq hkcard (by simp)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hk).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl H) e)⟩⟩

/-- In the nonnormal branch the Sylow two-core has order `2^(a-1)` and the
quotient is the symmetric group on three labels. -/
theorem odd_part_three_quotient_of_nonnormal_sylow_two {G : Type*} [Group G] [Finite G] {a : ℕ}
    [Fact (Nat.Prime 2)] (P : Sylow 2 G) (hG : Nat.card G = 3 * 2 ^ a) (hn : ¬ (P : Subgroup G).Normal) :
    0 < a ∧ Nat.card (P : Subgroup G).normalCore = 2 ^ (a - 1) ∧
      Nonempty ((G ⧸ (P : Subgroup G).normalCore) ≃* Equiv.Perm (Fin 3)) := by
  let H := (P : Subgroup G)
  have hH : H.index = 3 := (sylow_two_order_and_index_of_card_three_mul P hG).2
  have hi := (index_three_core_cases H hH).resolve_left (mt (normal_iff_index_three_core H hH).2 hn)
  have hcard := H.normalCore.index_mul_card
  rw [hi, hG] at hcard
  have hpow : 2 * Nat.card H.normalCore = 2 ^ a := by omega
  have ha : 0 < a := by
    by_contra! ha
    have hae : a = 0 := by omega
    simp [hae] at hpow
  have horder : Nat.card H.normalCore = 2 ^ (a - 1) := by
    have he : 2 ^ a = 2 ^ (a - 1) * 2 := by
      rw [← pow_succ, show a - 1 + 1 = a by omega]
    omega
  exact ⟨ha, horder, ⟨quotient_core_mulEquiv_perm_three H hH hn⟩⟩

end Erdos1160

/-- info: 'Erdos1160.odd_part_three_split_of_normal_sylow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_three_split_of_normal_sylow_two

/-- info: 'Erdos1160.odd_part_three_quotient_of_nonnormal_sylow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_three_quotient_of_nonnormal_sylow_two
