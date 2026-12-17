module

public import Erdos1160.NormalPrime
public import Erdos1160.SmallValues
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow

/-!
# A normal prime-order subgroup at a smaller cofactor

Sylow's congruence makes the Sylow subgroup of order `p` unique when its
index is less than `p`.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- If a prime exceeds the cofactor in the group's order, its Sylow subgroup is normal. -/
theorem exists_normal_prime_of_card_mul_of_lt {G : Type*} [Group G] [Finite G]
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : m < p) (hG : Nat.card G = p * m) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.choice inferInstance
  have hndvd : ¬ p ∣ m := fun h => (not_le_of_gt hmp) (Nat.le_of_dvd hm h)
  have hP : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero, pow_one]
  have hindex : P.index = m := by
    have h := P.1.card_mul_index
    rw [hP, hG] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hs : Nat.card (Sylow p G) < p := (Nat.le_of_dvd hm (hindex ▸ P.card_dvd_index)).trans_lt hmp
  have hmod := card_sylow_modEq_one (p := p) (G := G)
  change Nat.card (Sylow p G) % p = 1 % p at hmod
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hp.one_lt] at hmod
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hmod.le
  exact ⟨P, P.normal_of_subsingleton, hP⟩

/-- Groups of order `p * m` for `m < p` contribute at most `m` classes per
class of groups of order `m`. -/
theorem g_prime_mul_le_of_lt {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : m < p) :
    g (p * m) ≤ m * g m := by
  let : Fact p.Prime := ⟨hp⟩
  have hcop := hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hmp) (Nat.le_of_dvd hm h))
  have horders : {G : FiniteGrp.{0} | Nat.card G = p * m} =
      {G : FiniteGrp.{0} | Nat.card G = p * m ∧ HasNormalPrime p G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_prime_of_card_mul_of_lt hp hm hmp h⟩, And.left⟩
  calc
    g (p * m) = gWith (HasNormalPrime p) (p * m) := by
      unfold g gWith
      rw [horders]
    _ ≤ m * g m := normal_prime_classes_le p m hcop

/-- There are at most two isomorphism classes of order twice an odd prime. -/
theorem g_twice_prime_le_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : g (2 * p) ≤ 2 := by
  simpa only [mul_comm p 2, g_prime Nat.prime_two, mul_one] using
    (g_prime_mul_le_of_lt hp (by decide : 0 < 2) hp2)

/-- The cyclic and dihedral groups give exactly two classes of order twice
an odd prime. -/
theorem g_twice_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : g (2 * p) = 2 := by
  apply le_antisymm (g_twice_prime_le_two hp hp2)
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (2 * p) := ⟨Nat.mul_ne_zero two_ne_zero hp.ne_zero⟩
  let A := FiniteGrp.of (Multiplicative (ZMod (2 * p)))
  let B := FiniteGrp.of (DihedralGroup p)
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod (2 * p))))
  have hA : Nat.card A = 2 * p := by
    change Nat.card (Multiplicative (ZMod (2 * p))) = 2 * p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 2 * p := DihedralGroup.nat_card
  have hne : cls A ≠ cls B := by
    intro h
    obtain ⟨e⟩ := (cls_eq_iff A B).1 h
    exact DihedralGroup.not_isCyclic (by omega) (isCyclic_of_surjective e e.surjective)
  have hsub : ({cls A, cls B} : Set _) ⊆ cls '' {G : FiniteGrp.{0} | Nat.card G = 2 * p} := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨A, hA, rfl⟩
    · exact ⟨B, hB, rfl⟩
  change 2 ≤ (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 * p}).ncard
  calc
    2 = ({cls A, cls B} : Set _).ncard := (Set.ncard_pair hne).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (classes_finite (2 * p))

/-- info: 'Erdos1160.g_twice_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_twice_prime

end Erdos1160
