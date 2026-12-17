module

public import Erdos1160.FixedSocleOuterCount
public import Erdos1160.ProjectiveTorusNormalizer

/-!
# Outer automorphisms from a marked torus permutation action
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

/-- If the automorphisms fixing an ordered pair act faithfully on the
remaining points and normalize its inner torus, the matching inner
orbit size cancels when passing to outer automorphisms. -/
theorem mul_card_outer_le_torus_normalizer {G X : Type*} [Group G] [Finite G] [Finite X]
    (H : Subgroup (MulAut G)) (s : Perm X) (f : H →* Perm X) (hf : Function.Injective f)
    (hN : f.range ≤ normalizer (zpowers s : Set (Perm X)))
    (hconj : Function.Injective (MulAut.conj (G := G))) {m : ℕ}
    (hindex : m * H.index ≤ Nat.card G) :
    m * Nat.card (OuterAutomorphismGroup G) ≤ Nat.card (normalizer (zpowers s : Set (Perm X))) := by
  let : Finite (MulAut G) :=
    Finite.of_injective (fun a : MulAut G => (a : G → G)) DFunLike.coe_injective
  let I := (MulAut.conj (G := G)).range
  have hI : Nat.card I = Nat.card G := (Nat.card_congr (MonoidHom.ofInjective hconj).toEquiv).symm
  have hcard := I.card_eq_card_quotient_mul_card_subgroup
  rw [hI] at hcard
  have hH : Nat.card H ≤ Nat.card (normalizer (zpowers s : Set (Perm X))) := by
    rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
    exact Subgroup.card_le_of_le hN
  apply le_trans _ hH
  apply Nat.le_of_mul_le_mul_right (c := Nat.card G) _ Nat.card_pos
  calc
    _ = m * (Nat.card (OuterAutomorphismGroup G) * Nat.card G) := Nat.mul_assoc _ _ _
    _ = m * (H.index * Nat.card H) := by rw [← hcard, H.index_mul_card]
    _ = (m * H.index) * Nat.card H := (Nat.mul_assoc _ _ _).symm
    _ ≤ Nat.card G * Nat.card H := Nat.mul_le_mul_right _ hindex
    _ = _ := Nat.mul_comm _ _

end Erdos1160

/-- info: 'Erdos1160.mul_card_outer_le_torus_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_card_outer_le_torus_normalizer
