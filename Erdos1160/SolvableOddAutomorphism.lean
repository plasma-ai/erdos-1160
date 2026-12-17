module

public import Erdos1160.CharacteristicAutomorphismKernel
public import Erdos1160.OddNilpotentAut
public import Mathlib.GroupTheory.Solvable

@[expose] public section

namespace Erdos1160

universe u

/-- The Sylow two-subgroups of the automorphism group of a finite solvable
group of odd order have order at most the square of the group order. -/
theorem card_sylow_two_mulAut_odd_solvable_le
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]
    (hG : Odd (Nat.card G)) (S : Sylow 2 (MulAut G)) :
    Nat.card S ≤ Nat.card G ^ 2 := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    rcases subsingleton_or_nontrivial G with h | h
    · let : Subsingleton G := h
      simpa only [hcard] using card_sylow_two_mulAut_odd_nilpotent_le hG S
    · let : Nontrivial G := h
      let N := commutator G
      let : N.Characteristic := inferInstanceAs ((commutator G).Characteristic)
      have hN : Odd (Nat.card N) := hG.of_dvd_nat N.card_subgroup_dvd_card
      have hQ : Odd (Nat.card (G ⧸ N)) := hG.of_dvd_nat N.card_quotient_dvd_card
      have hlt : Nat.card N < n :=
        (Subgroup.card_lt_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial G)).trans_eq
          (Subgroup.card_top.trans hcard)
      obtain ⟨A, B, f, hf⟩ := exists_sylow_two_mulAut_embedding N hN S
      have hA : Nat.card A ≤ Nat.card N ^ 2 := ih (Nat.card N) hlt hN A rfl
      have hB : Nat.card B ≤ Nat.card (G ⧸ N) ^ 2 := by
        let : CommGroup (G ⧸ N) := inferInstanceAs (CommGroup (Abelianization G))
        exact card_sylow_two_mulAut_odd_nilpotent_le hQ B
      calc
        _ ≤ Nat.card (A × B) := Nat.card_le_card_of_injective f hf
        _ = Nat.card A * Nat.card B := Nat.card_prod _ _
        _ ≤ Nat.card N ^ 2 * Nat.card (G ⧸ N) ^ 2 := Nat.mul_le_mul hA hB
        _ = _ := by
          rw [← mul_pow, show Nat.card (G ⧸ N) = N.index from rfl, N.card_mul_index, hcard]

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_mulAut_odd_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_odd_solvable_le
