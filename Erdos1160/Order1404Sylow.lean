module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.SylowCore

/-!
# The Sylow thirteen action at order 1404

The action on twenty-seven Sylow thirteen subgroups has kernel of order
one, two, or four.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- A faithful conjugation action on twenty-seven Sylow thirteen subgroups. -/
def HasFaithfulOrder1404SylowAction (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 13 G) = 27 ∧ Function.Injective (MulAction.toPermHom G (Sylow 13 G))

/-- A group at order 1404 has a normal subgroup of order thirteen, two, or
four, or acts faithfully on its twenty-seven Sylow thirteen subgroups. -/
theorem order1404_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 1404) :
    HasNormalPrime 13 G ∨ HasNormalPrime 2 G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) ∨ HasFaithfulOrder1404SylowAction G := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  have hP (Q : Sylow 13 G) : Nat.card Q = 13 ∧ Q.index = 108 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 108) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 108 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ n : Fin 109, (n : ℕ) ∣ 108 → (n : ℕ) ≡ 1 [MOD 13] →
      (n : ℕ) = 1 ∨ (n : ℕ) = 27 := by decide +kernel
  have hc : Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 27 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 13 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 13 G)
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 13 G) => u P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 52 := by
    have h := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hk13 : ¬ 13 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hk52 : Nat.card f.ker ∣ 52 := hN ▸ Subgroup.card_dvd_of_le hle
  have hKtest : ∀ n : Fin 53, (n : ℕ) ∣ 52 → ¬ 13 ∣ (n : ℕ) →
      (n : ℕ) = 1 ∨ (n : ℕ) = 2 ∨ (n : ℕ) = 4 := by decide +kernel
  rcases hKtest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk52)⟩ hk52 hk13 with hk | hk | hk
  · have hf := (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq hk)
    exact Or.inr (Or.inr (Or.inr ⟨hc, hf⟩))
  · exact Or.inr (Or.inl ⟨f.ker, inferInstance, hk⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f.ker, inferInstance, hk⟩))

end Erdos1160

/-- info: 'Erdos1160.order1404_sylow_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1404_sylow_cases
