module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.SylowCore

/-!
# The Sylow eleven action at order 1320
-/

@[expose] public section

open CategoryTheory Equiv Subgroup

namespace Erdos1160

/-- A faithful conjugation action on twelve Sylow eleven subgroups. -/
def Order1320FaithfulSylowEleven (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 11 G) = 12 ∧ Function.Injective (MulAction.toPermHom G (Sylow 11 G))

private theorem normal_five_of_small_kernel {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 5 ∨ Nat.card K = 10) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 K := default
  have hP : Nat.card P = 5 ∧ P.index ∣ 2 := by
    rcases hK with h | h
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1)
        h (by decide)
      exact ⟨hcard, hidx ▸ one_dvd 2⟩
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2)
        h (by decide)
      exact ⟨hcard, hidx ▸ dvd_rfl⟩
  have hd : Nat.card (Sylow 5 K) ∣ 2 := P.card_dvd_index.trans hP.2
  have hmod := card_sylow_modEq_one 5 K
  change Nat.card (Sylow 5 K) % 5 = 1 at hmod
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

/-- The conjugation action on Sylow eleven subgroups gives four families. -/
theorem order1320_sylow_eleven_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 1320) :
    HasNormalPrime 11 G ∨ HasNormalPrime 5 G ∨ HasNormalPrime 2 G ∨
      Order1320FaithfulSylowEleven G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 120 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 120) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 120 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 121, (d : ℕ) ∣ 120 → (d : ℕ) ≡ 1 [MOD 11] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 12 := by decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 11 G) with h1 | hcount
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · change Nat.card (Sylow 11 G) = 12 at hcount
    let f := MulAction.toPermHom G (Sylow 11 G)
    let H := normalizer (P : Set G)
    have hKH : f.ker ≤ H := by
      intro x hx
      apply Sylow.smul_eq_iff_mem_normalizer.mp
      exact congrArg (fun u : Perm (Sylow 11 G) => u P) (MonoidHom.mem_ker.mp hx)
    have hH : Nat.card H = 110 := by
      have hh := H.card_mul_index
      change Nat.card H * (normalizer (P : Set G)).index = _ at hh
      rw [← P.card_eq_index_normalizer, hcount, hG] at hh
      omega
    have hnot : ¬ 11 ∣ Nat.card f.ker :=
      not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hcount]; decide)
    have hd110 : Nat.card f.ker ∣ 110 := hH ▸ Subgroup.card_dvd_of_le hKH
    have hd10 : Nat.card f.ker ∣ 10 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hnot).symm.dvd_of_dvd_mul_left
        (show Nat.card f.ker ∣ 11 * 10 from hd110)
    have hcases : ∀ d : Fin 11, (d : ℕ) ∣ 10 →
        (d : ℕ) = 1 ∨ (d : ℕ) = 2 ∨ ((d : ℕ) = 5 ∨ (d : ℕ) = 10) := by decide +kernel
    rcases hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd10)⟩ hd10 with hK | hK | hK
    · have hfaithful := (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq hK)
      exact Or.inr (Or.inr (Or.inr ⟨hcount, hfaithful⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨f.ker, inferInstance, hK⟩))
    · exact Or.inr (Or.inl (normal_five_of_small_kernel f.ker hK))

end Erdos1160

/-- info: 'Erdos1160.order1320_sylow_eleven_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1320_sylow_eleven_cover
