module

public import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Normalizers of a prime cycle with one fixed point
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- A permutation of order `p` on `p + 1` letters has one nontrivial cycle. -/
theorem cycleType_order_prime_on_succ {p : ℕ} [Fact p.Prime] (x : Perm (Fin (p + 1)))
    (hx : orderOf x = p) : x.cycleType = {p} := by
  have hp : p.Prime := Fact.out
  have hcycle := Perm.isCycle_of_prime_order' (σ := x) (hx.symm ▸ hp) (by
    rw [hx, Fintype.card_fin]
    have := hp.one_lt
    omega)
  rw [hcycle.cycleType, ← hcycle.orderOf, hx]

/-- The normalizer of a prime cycle with one fixed point has order dividing
the product of the cycle length and the order of its automorphism group. -/
theorem card_normalizer_of_prime_cycle_dvd {p : ℕ} [Fact p.Prime]
    (C : Subgroup (Perm (Fin (p + 1)))) (hC : Nat.card C = p) :
    Nat.card (Subgroup.normalizer (C : Set (Perm (Fin (p + 1))))) ∣ p * (p - 1) := by
  let A := Perm (Fin (p + 1))
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : A) = p := (Subgroup.orderOf_coe x).trans hx
  have htype := cycleType_order_prime_on_succ (x : A) hx'
  have hcentralizer : Nat.card (Subgroup.centralizer ({(x : A)} : Set A)) = p := by
    rw [Perm.nat_card_centralizer, htype, Fintype.card_fin]
    simp
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ∣ p := by
    change Nat.card C.normalizerMonoidHom.ker ∣ p
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set A))).toEquiv]
    have hle : Subgroup.centralizer (C : Set A) ≤ Subgroup.centralizer ({(x : A)} : Set A) :=
      Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.property)
    calc
      _ ∣ Nat.card (Subgroup.centralizer ({(x : A)} : Set A)) := Subgroup.card_dvd_of_le hle
      _ = p := hcentralizer
  have haut : Nat.card (MulAut C) = p - 1 := by
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime (show p.Prime from Fact.out)]
  have hrange : Nat.card f.range ∣ p - 1 := haut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_dvd_mul hker hrange

end Erdos1160

/-- info: 'Erdos1160.card_normalizer_of_prime_cycle_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normalizer_of_prime_cycle_dvd
