module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.Order1092SmallQuotient
import Erdos1160.SylowCore

/-!
# Faithfulness of the nonnormal Sylow thirteen action at order 1092

An action kernel has order dividing six. Every nontrivial possibility
leaves a quotient with a normal Sylow thirteen subgroup, which lifts
to the ambient group.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

/-- With no normal subgroup of order thirteen, a group of order 1092
acts faithfully on its fourteen Sylow thirteen subgroups. -/
theorem order1092_sylow_thirteen_faithful (G : FiniteGrp.{0}) (hG : Nat.card G = 1092)
    (hn : ¬ HasNormalPrime 13 G) :
    Nat.card (Sylow 13 G) = 14 ∧
      Function.Injective (MulAction.toPermHom G (Sylow 13 G)) := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  have hP (Q : Sylow 13 G) : Nat.card Q = 13 ∧ Q.index = 84 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 84) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 84 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 85, (d : ℕ) ∣ 84 → (d : ℕ) ≡ 1 [MOD 13] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 14 := by decide +kernel
  have hcount : Nat.card (Sylow 13 G) = 14 := by
    rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
        (card_sylow_modEq_one 13 G) with h | h
    · let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp h.le
      exact (hn ⟨P, P.normal_of_subsingleton, (hP P).1⟩).elim
    · exact h
  let f := MulAction.toPermHom G (Sylow 13 G)
  let H := Subgroup.normalizer (P : Set G)
  have hKH : f.ker ≤ H := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 13 G) => u P) (MonoidHom.mem_ker.mp hx)
  have hH : Nat.card H = 78 := by
    have hh := H.card_mul_index
    change Nat.card H * (Subgroup.normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hnot : ¬ 13 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hcount]; decide)
  have hd78 : Nat.card f.ker ∣ 78 := hH ▸ Subgroup.card_dvd_of_le hKH
  have hd6 : Nat.card f.ker ∣ 6 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr hnot).symm.dvd_of_dvd_mul_left
      (show Nat.card f.ker ∣ 13 * 6 from hd78)
  have hKtests : ∀ d : Fin 7, (d : ℕ) ∣ 6 →
      (d : ℕ) = 1 ∨ ((d : ℕ) = 2 ∨ (d : ℕ) = 3 ∨ (d : ℕ) = 6) := by decide +kernel
  rcases hKtests ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd6)⟩ hd6 with hK | hK
  · exact ⟨hcount, (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq hK)⟩
  · exact (hn (order1092_normal_thirteen_of_small_kernel G hG f.ker hK)).elim

end Erdos1160

/--
info: 'Erdos1160.order1092_sylow_thirteen_faithful' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1092_sylow_thirteen_faithful
