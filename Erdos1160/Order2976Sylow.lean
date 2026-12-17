module

public import Erdos1160.FiniteOddNonsolvableCounts

import Erdos1160.FourSylowThree
import Erdos1160.SylowCore

/-!
# Faithfulness of the Sylow 31 action at order 2976

A normal Sylow 31 subgroup leaves a solvable quotient of order 96.
A nontrivial kernel on the 32 Sylow subgroups has order three and
leaves a solvable quotient of order 992.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

/-- Every nonsolvable group of order 2976 acts faithfully on its 32 Sylow 31 subgroups. -/
theorem order2976_sylow_thirty_one_faithful (G : FiniteGrp.{0}) (hG : Nat.card G = 2976)
    (hn : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 31 G) = 32 ∧
      Function.Injective (MulAction.toPermHom G (Sylow 31 G)) := by
  classical
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let P : Sylow 31 G := default
  have hP (Q : Sylow 31 G) : Nat.card Q = 31 ∧ Q.index = 96 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 96) hG (by decide)
  have hd : Nat.card (Sylow 31 G) ∣ 96 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 97, (d : ℕ) ∣ 96 → (d : ℕ) ≡ 1 [MOD 31] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 32 := by decide +kernel
  have hcount : Nat.card (Sylow 31 G) = 32 := by
    rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
        (card_sylow_modEq_one 31 G) with h | h
    · let : Subsingleton (Sylow 31 G) := Finite.card_le_one_iff_subsingleton.mp h.le
      let : P.toSubgroup.Normal := P.normal_of_subsingleton
      let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
      let : Group.IsSolvable (G ⧸ P.toSubgroup) :=
        isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (G ⧸ P.toSubgroup)) (by
          change (Nat.card (G ⧸ P.toSubgroup)).primeFactors.card ≤ 2
          rw [← P.toSubgroup.index_eq_card, (hP P).2]
          decide +kernel)
      exact (hn (Group.isSolvable_of_subgroup_quotient P.toSubgroup)).elim
    · exact h
  let f := MulAction.toPermHom G (Sylow 31 G)
  let H := Subgroup.normalizer (P : Set G)
  have hKH : f.ker ≤ H := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 31 G) => u P) (MonoidHom.mem_ker.mp hx)
  have hH : Nat.card H = 93 := by
    have hh := H.card_mul_index
    change Nat.card H * (Subgroup.normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hnot : ¬ 31 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hcount]; decide)
  have hd93 : Nat.card f.ker ∣ 93 := hH ▸ Subgroup.card_dvd_of_le hKH
  have hd3 : Nat.card f.ker ∣ 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 31)).mpr hnot).symm.dvd_of_dvd_mul_left
      (show Nat.card f.ker ∣ 31 * 3 from hd93)
  rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h | h
  · exact ⟨hcount, (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq h)⟩
  · let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Group.IsNilpotent f.ker := (IsPGroup.of_card (p := 3) (n := 1) h).isNilpotent
    let : Group.IsSolvable (G ⧸ f.ker) :=
      isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (G ⧸ f.ker)) (by
        change (Nat.card (G ⧸ f.ker)).primeFactors.card ≤ 2
        rw [← f.ker.index_eq_card, f.ker.index_eq_card_div, hG, h]
        decide +kernel)
    exact (hn (Group.isSolvable_of_subgroup_quotient f.ker)).elim

end Erdos1160
