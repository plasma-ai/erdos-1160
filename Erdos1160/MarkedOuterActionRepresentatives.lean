module

public import Erdos1160.InnerAutomorphismQuotient
public import Erdos1160.MarkedSolvableActionRepresentatives
import Erdos1160.BinaryOddSylowAut

/-!
# Outer action representatives for groups with an odd subgroup and marked generators
-/

@[expose] public section

namespace Erdos1160

/-- The odd Sylow bound for automorphisms of a finite two-group also bounds
the odd factors in the number of outer action representatives. Conjugation
to a representative is induced by an automorphism of the two-group. -/
theorem exists_outer_action_representatives_of_solvable_odd_subgroup
    {N Q : Type} [Group N] [Finite N] [Group Q] {a : ℕ} (hN : Nat.card N = 2 ^ a)
    (H : Subgroup Q) [Finite H] [Group.IsSolvable H] {t : ℕ} (x : Fin t → Q)
    (hgen : H ⊔ Subgroup.closure (Set.range x) = ⊤) (hodd : Odd (Nat.card H)) :
    let O := MulAut N ⧸ (MulAut.conj : N →* MulAut N).range
    ∃ I : Type, ∃ _ : Finite I, ∃ ψ : I → (Q →* O),
      Nat.card I ≤ (4 ^ a) ^ (Nat.card H).primeFactorsList.length * Nat.card O ^ t ∧
        ∀ φ : Q →* O, ∃ i : I, ∃ α : MulAut N,
          (MulAut.conj (QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range α)).toMonoidHom.comp
            φ = ψ i := by
  intro O
  let : Finite (MulAut N) :=
    Finite.of_injective (fun α : MulAut N => (α : N → N)) DFunLike.coe_injective
  let π : MulAut N →* O := QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  let : Finite O := Finite.of_surjective π hπ
  have hB (p : ℕ) (S : Subgroup O) (hp : p.Prime) (hp2 : p ≠ 2) (hS : IsPGroup p S) :
      Nat.card S ≤ 4 ^ a := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨R, hR⟩ := hS.exists_le_sylow
    obtain ⟨T, hT⟩ := Sylow.mapSurjective_surjective hπ p R
    have hmap : (R : Subgroup O) = (T : Subgroup (MulAut N)).map π := by
      rw [← hT, Sylow.coe_mapSurjective]
    calc
      Nat.card S ≤ Nat.card (R : Subgroup O) := Subgroup.card_le_of_le hR
      _ = Nat.card ((T : Subgroup (MulAut N)).map π) := by rw [hmap]
      _ ≤ Nat.card T :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_map_dvd (H := (T : Subgroup (MulAut N))) π)
      _ ≤ 4 ^ a := card_sylow_odd_prime_mulAut_le_four_pow hp2 hN T
  obtain ⟨I, hI, ψ, hcard, hcover⟩ :=
    exists_hom_representatives_of_solvable_odd_subgroup (A := O) H x hgen hodd (4 ^ a) hB
  refine ⟨I, hI, ψ, hcard, fun φ => ?_⟩
  obtain ⟨i, u, hu⟩ := hcover φ
  obtain ⟨α, rfl⟩ := hπ u
  exact ⟨i, α, hu⟩

end Erdos1160

/-- info: 'Erdos1160.exists_outer_action_representatives_of_solvable_odd_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_outer_action_representatives_of_solvable_odd_subgroup
