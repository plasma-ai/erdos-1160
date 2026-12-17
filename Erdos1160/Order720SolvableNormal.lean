module

public import Erdos1160.BinaryCoordinates
public import Erdos1160.NormalPrime

import all Erdos1160.OrderThreeHundredSixtySolvableNormal

/-!
# Normal elementary abelian subgroups at order 720
-/

@[expose] public section

namespace Erdos1160

private theorem prime_power_cases_of_divides_order720 {p r : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hd : p ^ r ∣ 720) :
    (p = 2 ∧ (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4)) ∨
      (p = 3 ∧ (r = 1 ∨ r = 2)) ∨ (p = 5 ∧ r = 1) := by
  have hpd : p ∣ 720 := (pow_one p ▸ pow_dvd_pow p (show 1 ≤ r by omega)).trans hd
  have hfactor : p ∣ 2 ^ 4 * 3 ^ 2 * 5 := hpd
  have heq {q : ℕ} (hq : q.Prime) (hdq : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp hdq).resolve_left hp.ne_one
  rcases hp.dvd_mul.mp hfactor with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have hp2 := heq Nat.prime_two (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 5 ≤ r := fun hl => (by decide : ¬ 2 ^ 5 ∣ 720) ((pow_dvd_pow 2 hl).trans hd)
      exact Or.inl ⟨rfl, by omega⟩
    · have hp3 := heq Nat.prime_three (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 3 ≤ r := fun hl => (by decide : ¬ 3 ^ 3 ∣ 720) ((pow_dvd_pow 3 hl).trans hd)
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · have hp5 := heq Nat.prime_five h
    subst p
    have hl : ¬ 2 ≤ r := fun hl => (by decide : ¬ 5 ^ 2 ∣ 720) ((pow_dvd_pow 5 hl).trans hd)
    exact Or.inr (Or.inr ⟨rfl, by omega⟩)

private theorem exists_binary_equiv_of_order720_kernel {N : Type*} [Group N] [Finite N]
    {r : ℕ} (hcard : Nat.card N = 2 ^ r) (hpow : ∀ x : N, x ^ 2 = 1) :
    Nonempty (N ≃* Multiplicative (Fin r → ZMod 2)) := by
  obtain ⟨d, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hpow
  have he := Nat.card_congr e.toEquiv
  change Nat.card N = Nat.card (Fin d → ZMod 2) at he
  rw [hcard, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at he
  have hd : d = r := (Nat.pow_right_injective (by decide : 1 < 2) he).symm
  subst d
  exact ⟨e⟩

/-- A nontrivial solvable normal subgroup of a group of order 720 supplies
a normal elementary abelian kernel of one of the indicated orders. -/
theorem order720_solvable_normal_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 720)
    (K : Subgroup G) [K.Normal] [Group.IsSolvable K] (hK : K ≠ ⊥) :
    HasNormalPrime 2 G ∨ HasNormalPrime 3 G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) ∨ HasNormalPrime 5 G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 2))) ∨
      (∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 4 → ZMod 2))) ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) := by
  obtain ⟨N, p, r, hN, hp, hr, hcard, hpow⟩ :=
    exists_normal_prime_exponent_of_nontrivial_solvable_normal K hK
  have hd : p ^ r ∣ 720 := hcard ▸ hG ▸ N.card_subgroup_dvd_card
  rcases prime_power_cases_of_divides_order720 hp hr hd with
    ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨N, hN, hcard⟩
  · exact Or.inr (Or.inr (Or.inl ⟨N, hN, hcard⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨N, hN, exists_binary_equiv_of_order720_kernel hcard hpow⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨N, hN, exists_binary_equiv_of_order720_kernel hcard hpow⟩)))))
  · exact Or.inr (Or.inl ⟨N, hN, hcard⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨N, hN, hcard⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨N, hN, hcard⟩)))

end Erdos1160

/-- info: 'Erdos1160.order720_solvable_normal_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order720_solvable_normal_cases
