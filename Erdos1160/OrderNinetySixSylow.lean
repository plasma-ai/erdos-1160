module

public import Erdos1160.FourSylowThree
public import Erdos1160.OddPartThreeCore

/-!
# Sylow alternatives at order ninety-six

The number of Sylow three subgroups is one, four, or sixteen. The four-point
action gives a normal Sylow two subgroup or a symmetric quotient with
kernel of order four.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- If neither Sylow subgroup is normal, a group of order ninety-six has
sixteen Sylow three subgroups or a symmetric quotient with kernel of order four. -/
theorem order_ninety_six_of_nonnormal_sylows {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 96) [Fact (Nat.Prime 2)] [Fact (Nat.Prime 3)]
    (P : Sylow 3 G) (Q : Sylow 2 G) (hP : ¬ (P : Subgroup G).Normal) (hQ : ¬ (Q : Subgroup G).Normal) :
    Nat.card (Sylow 3 G) = 16 ∨ ∃ f : G →* Perm (Fin 4), Function.Surjective f ∧ Nat.card f.ker = 4 := by
  classical
  have hindex : P.index = 32 :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P (a := 5) (by decide) hG).2
  have hd : Nat.card (Sylow 3 G) ∣ 32 := hindex ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 3 G
  have hb := Nat.le_of_dvd (by decide : 0 < 32) hd
  have hne : Nat.card (Sylow 3 G) ≠ 1 := by
    intro h
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.1 h.le
    exact hP P.normal_of_subsingleton
  have hc : Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 16 := by
    interval_cases h : Nat.card (Sylow 3 G)
    all_goals norm_num [h, Nat.ModEq] at *
  rcases hc with h | h
  · rcases odd_part_three_of_four_sylows (a := 5) hG h with ⟨N, hNor, hN⟩ | ⟨f, hf, hker⟩
    · have hpow : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hG, hN]
        decide +kernel
      let R : Sylow 2 G := Sylow.ofCard N hpow
      let : (R : Subgroup G).Normal := hNor
      have heq : Q = R := by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G R Q
        rw [Sylow.smul_eq_of_normal] at hg
        exact hg.symm
      exact (hQ (heq ▸ hNor)).elim
    · exact Or.inr ⟨f, hf, by omega⟩
  · exact Or.inl h

/-- info: 'Erdos1160.order_ninety_six_of_nonnormal_sylows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_ninety_six_of_nonnormal_sylows

end Erdos1160
