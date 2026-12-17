module

public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.NilpotentActionRepresentatives
public import Erdos1160.NormalSylowTwoNilpotentComplementTail

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- Actions of an odd nilpotent complement on a binary kernel have at most
the stated number of representatives up to an isomorphism of split extensions. -/
theorem exists_nilpotent_complement_action_representatives
    {N H : Type} [Group N] [Finite N] [Group H] [Finite H] [Group.IsNilpotent H]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (hOdd : Odd (Nat.card H)) :
    ∃ (I : Type) (_ : Finite I) (ψ : I → (H →* MulAut N)),
      Nat.card I ≤ Nat.card H ^ (2 * a) ∧
        ∀ φ : H →* MulAut N, ∃ i, Nonempty (N ⋊[φ] H ≃* N ⋊[ψ i] H) := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hcap (p : ℕ) (P : Subgroup (MulAut N)) (hp : p.Prime) (hp2 : p ≠ 2)
      (hP : IsPGroup p P) : Nat.card P ≤ 4 ^ a := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, hS⟩ := hP.exists_le_sylow
    exact (Subgroup.card_le_of_le hS).trans
      (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN S)
  obtain ⟨I, hI, ψ, hcard, hrep⟩ :=
    exists_nilpotent_odd_hom_representatives H (MulAut N) hOdd (4 ^ a) hcap
  refine ⟨I, hI, ψ, hcard.trans (primary_action_product_weight_le a _ Nat.card_pos.ne'), fun φ => ?_⟩
  obtain ⟨i, u, hu⟩ := hrep φ
  have hcongr : (MulAut.conj u).toMonoidHom.comp
      (φ.comp (MulEquiv.refl H).symm.toMonoidHom) = ψ i := by
    convert hu using 1
    ext x y
    rfl
  refine ⟨i, ⟨?_⟩⟩
  rw [← hcongr]
  exact SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl H)

/-- Count groups with a normal Sylow two-subgroup and a nilpotent odd complement. -/
theorem normal_sylow_two_nilpotent_complement_classes_le (a b : ℕ) (hb : Odd b) :
    gWith (HasNormalSylowTwoWithNilpotentComplement b) (2 ^ a * b) ≤
      g (2 ^ a) * (gWith (fun H => Group.IsNilpotent H) b * b ^ (2 * a)) := by
  apply normal_sylow_two_nilpotent_complement_classes_le_of_representatives a b _ hb
  intro N H hN hH hnil
  let : Group.IsNilpotent H := hnil
  obtain ⟨I, hI, ψ, hcard, hψ⟩ :=
    exists_nilpotent_complement_action_representatives hN (hH.symm ▸ hb)
  change Nat.card I ≤ Nat.card H ^ (2 * a) at hcard
  exact ⟨I, hI, ψ, hH ▸ hcard, hψ⟩

/-- The classes with a normal Sylow two-subgroup and a nilpotent odd complement
fit the stated share of the dyadic count above the cutoff. -/
theorem mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le
    {M C m L : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m)
    (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasNormalSylowTwoWithNilpotentComplement (oddPart n)) n) ≤ g (2 ^ m) := by
  apply mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le_of_representatives
    hpower hm hM hbudget
  intro a b hb N H hN hH hnil
  let : Group.IsNilpotent H := hnil
  obtain ⟨I, hI, ψ, hcard, hψ⟩ :=
    exists_nilpotent_complement_action_representatives hN (hH.symm ▸ hb)
  change Nat.card I ≤ Nat.card H ^ (2 * a) at hcard
  exact ⟨I, hI, ψ, hH ▸ hcard, hψ⟩

end Erdos1160

/-- info: 'Erdos1160.exists_nilpotent_complement_action_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nilpotent_complement_action_representatives

/-- info: 'Erdos1160.mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le
