module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.OrderTwoHundredSixtyFourCore
import Erdos1160.SylowCore
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# Faithfulness of the nonnormal Sylow eleven action at order 660

An action kernel of order five would leave an order-132 quotient.
Its normal eleven subgroup lifts through the kernel.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

/-- If a group of order 660 has no normal subgroup of order eleven, its
conjugation action on the twelve Sylow eleven subgroups is faithful. -/
theorem order660_sylow_eleven_faithful (G : FiniteGrp.{0}) (hG : Nat.card G = 660)
    (hn : ¬ HasNormalPrime 11 G) :
    Nat.card (Sylow 11 G) = 12 ∧
      Function.Injective (MulAction.toPermHom G (Sylow 11 G)) := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 60 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 60) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 60 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 61, (d : ℕ) ∣ 60 → (d : ℕ) ≡ 1 [MOD 11] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 12 := by decide +kernel
  have hcount : Nat.card (Sylow 11 G) = 12 := by
    rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
        (card_sylow_modEq_one 11 G) with h | h
    · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h.le
      exact (hn ⟨P, P.normal_of_subsingleton, (hP P).1⟩).elim
    · exact h
  let f := MulAction.toPermHom G (Sylow 11 G)
  let H := Subgroup.normalizer (P : Set G)
  have hKH : f.ker ≤ H := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 11 G) => u P) (MonoidHom.mem_ker.mp hx)
  have hH : Nat.card H = 55 := by
    have hh := H.card_mul_index
    change Nat.card H * (Subgroup.normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hnot : ¬ 11 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hcount]; decide)
  have hd55 : Nat.card f.ker ∣ 55 := hH ▸ Subgroup.card_dvd_of_le hKH
  have hd5 : Nat.card f.ker ∣ 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hnot).symm.dvd_of_dvd_mul_left
      (show Nat.card f.ker ∣ 11 * 5 from hd55)
  refine ⟨hcount, ?_⟩
  rcases (Nat.dvd_prime Nat.prime_five).mp hd5 with hK | hK
  · exact (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq hK)
  · have hQ : Nat.card (G ⧸ f.ker) = 132 := by
      rw [← f.ker.index_eq_card, f.ker.index_eq_card_div, hG, hK]
    obtain ⟨T, ht, hT⟩ := exists_normal_eleven_of_card_one_hundred_thirty_two
      (FiniteGrp.of (G ⧸ f.ker)) hQ
    apply (hn ?_).elim
    apply normal_prime_of_quotient_prime f.ker (by decide : Nat.Prime 11) hK (by decide) _ T ht hT
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 5) hd
    change d % 11 = 1 at hm
    omega

end Erdos1160

/--
info: 'Erdos1160.order660_sylow_eleven_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order660_sylow_eleven_faithful
