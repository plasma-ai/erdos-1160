module

public import Erdos1160.OddExtensionFibers

import Erdos1160.External.Burnside.Burnside
import Erdos1160.SolvableNormalElementary

/-!
# Normal elementary abelian subgroups at order 1296
-/

@[expose] public section

namespace Erdos1160

/-- A group has the specified normal elementary abelian kernel. -/
def HasOrder1296ElementaryKernel (p r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* ElementaryAbelianCoordinates p r)

private theorem order1296_prime_power_cases {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hd : p ^ r ∣ 1296) : (p = 2 ∨ p = 3) ∧ r ≤ 4 := by
  have hpd : p ∣ 2 ^ 4 * 3 ^ 4 := (pow_one p ▸ pow_dvd_pow p (show 1 ≤ r by omega)).trans hd
  have hp' : p = 2 ∨ p = 3 := by
    rcases hp.dvd_mul.mp hpd with h | h
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
    · exact Or.inr (((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  refine ⟨hp', ?_⟩
  by_contra! hs
  rcases hp' with rfl | rfl
  · exact (by decide : ¬ 2 ^ 5 ∣ 1296) ((pow_dvd_pow 2 hs).trans hd)
  · exact (by decide : ¬ 3 ^ 5 ∣ 1296) ((pow_dvd_pow 3 hs).trans hd)

/-- Every group of order 1296 has a normal elementary abelian subgroup
of prime two or three and positive rank at most four. -/
theorem order1296_normal_elementary_kernel (G : FiniteGrp.{0}) (hG : Nat.card G = 1296) :
    ∃ p r : ℕ, (p = 2 ∨ p = 3) ∧ 0 < r ∧ r ≤ 4 ∧ HasOrder1296ElementaryKernel p r G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Group.IsSolvable G := burnside_solvable (p := 2) (q := 3) (a := 4) (b := 4) hG
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  obtain ⟨N, p, r, hn, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := G)
  have hN : Nat.card N = p ^ r := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin r → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdiv : p ^ r ∣ 1296 := by rw [← hN, ← hG]; exact N.card_subgroup_dvd_card
  obtain ⟨hp', hr'⟩ := order1296_prime_power_cases hp hr hdiv
  exact ⟨p, r, hp', hr, hr', N, hn, ⟨e⟩⟩

end Erdos1160

/-- info: 'Erdos1160.order1296_normal_elementary_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1296_normal_elementary_kernel
