module

public import Erdos1160.OrderOneHundredEightyPermutationImage

import Erdos1160.SylowCore

/-!
# The Sylow five action at order 300

A nonnormal Sylow five subgroup gives a permutation action on six
points. Its image is the alternating group on five letters and its
kernel has order five.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem normal_sylow_five_over_normal_subgroup
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 300)
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 25 ∨ Nat.card K = 50) :
    ∃ P : Sylow 5 G, (P : Subgroup G).Normal := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let T : Sylow 5 K := default
  have hT : Nat.card T = 25 := by
    rw [T.card_eq_multiplicity]
    rcases hK with h | h <;> rw [h] <;> decide +kernel
  have hTI := T.toSubgroup.card_mul_index
  change Nat.card T * T.index = Nat.card K at hTI
  rw [hT] at hTI
  have hTidx : 0 < T.index ∧ T.index ≤ 2 := by omega
  have hN := (Nat.le_of_dvd hTidx.1 T.card_dvd_index).trans hTidx.2
  have hm := card_sylow_modEq_one 5 K
  change Nat.card (Sylow 5 K) % 5 = 1 % 5 at hm
  have hcount : Nat.card (Sylow 5 K) = 1 := by omega
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  let : (T : Subgroup K).Characteristic := T.characteristic_of_normal T.normal_of_subsingleton
  let P := (T : Subgroup K).map K.subtype
  have hP : Nat.card P = 5 ^ (Nat.card G).factorization 5 := by
    rw [Subgroup.card_map_of_injective K.subtype_injective, hG]
    rw [hT]
    decide +kernel
  exact ⟨Sylow.ofCard P hP, inferInstanceAs P.Normal⟩

/-- At order 300, the Sylow five subgroup is normal, or there is an
alternating quotient on five letters with kernel of order five. -/
theorem order_three_hundred_sylow_five_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 300) :
    (∃ P : Subgroup G, P.Normal ∧ Nat.card P = 25) ∨
      ∃ (N : Subgroup G) (_ : N.Normal), Nat.card N = 5 ∧
        Nonempty (G ⧸ N ≃* alternatingGroup (Fin 5)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP : Nat.card P = 25 ∧ P.index = 12 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 12) hG (by decide)
  have hd := P.card_dvd_index
  rw [hP.2] at hd
  have hl := Nat.le_of_dvd (by decide : 0 < 12) hd
  have hm := card_sylow_modEq_one 5 G
  have hcases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
    have h : ∀ d : Fin 13, (d : ℕ) ∣ 12 → (d : ℕ) ≡ 1 [MOD 5] →
        (d : ℕ) = 1 ∨ (d : ℕ) = 6 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le hl⟩ hd hm
  rcases hcases with h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  classical
  let u := MulAction.toPermHom G (Sylow 5 G)
  let e : Sylow 5 G ≃ Fin 6 := (Finite.equivFin (Sylow 5 G)).trans (finCongr h)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hker_le : f.ker ≤ Subgroup.normalizer (P : Set G) := by
    rw [hker]
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 5 G) => v P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 50 := by
    have he := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, h, hG] at he
    omega
  have hK : Nat.card f.ker ∣ 50 := hN ▸ Subgroup.card_dvd_of_le hker_le
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  have hRd : Nat.card f.range ∣ 300 := ⟨Nat.card f.ker, by simpa [mul_comm] using hprod.symm⟩
  have hRp : Nat.card f.range ∣ 720 := by
    have h := f.range.card_subgroup_dvd_card
    rw [Nat.card_perm, Nat.card_fin] at h
    exact h
  have hrange := Nat.le_of_dvd (by decide : 0 < 60) (Nat.dvd_gcd hRd hRp)
  have hKcases : (Nat.card f.ker = 5 ∨ Nat.card f.ker = 10) ∨
      (Nat.card f.ker = 25 ∨ Nat.card f.ker = 50) := by
    have hKpos : 0 < Nat.card f.ker := Nat.card_pos
    have hKmin : 5 ≤ Nat.card f.ker := by nlinarith
    have hcheck : ∀ d : Fin 51, (d : ℕ) ∣ 50 → 5 ≤ (d : ℕ) →
        ((d : ℕ) = 5 ∨ (d : ℕ) = 10) ∨ ((d : ℕ) = 25 ∨ (d : ℕ) = 50) := by decide +kernel
    exact hcheck ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK)⟩ hK hKmin
  have hKsmall : Nat.card f.ker = 5 ∨ Nat.card f.ker = 10 := by
    refine hKcases.resolve_right fun hk => ?_
    obtain ⟨Q, hQ⟩ := normal_sylow_five_over_normal_subgroup hG f.ker hk
    let : Unique (Sylow 5 G) := Q.unique_of_normal hQ
    have hQcard : Nat.card (Sylow 5 G) = 1 := Nat.card_unique
    omega
  have hRcases : Nat.card f.range = 60 ∨ Nat.card f.range = 30 := by
    rcases hKsmall with hK | hK
    · left
      rw [hK] at hprod
      omega
    · right
      rw [hK] at hprod
      omega
  obtain ⟨hR, ⟨v⟩⟩ := mulEquiv_alternating_five_of_perm_six_image f.range
    (Or.inr (Or.inr hRcases))
  have hk5 : Nat.card f.ker = 5 := by rw [hR] at hprod; omega
  exact Or.inr ⟨f.ker, inferInstance, hk5,
    ⟨(QuotientGroup.quotientKerEquivRange f).trans v⟩⟩

/--
info: 'Erdos1160.order_three_hundred_sylow_five_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_three_hundred_sylow_five_cases

end Erdos1160
