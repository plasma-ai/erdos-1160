module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Groups of order fifteen
-/

@[expose] public section

namespace Erdos1160

/-- Both Sylow subgroups of a group of order fifteen are normal, and the
product of their generators generates the group. -/
theorem isCyclic_of_card_fifteen {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 15) : IsCyclic G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 3 G := Classical.choice Sylow.nonempty
  let Q : Sylow 5 G := Classical.choice Sylow.nonempty
  have hP : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, hG]
    decide +kernel
  have hQ : Nat.card Q = 5 := by
    rw [Q.card_eq_multiplicity, hG]
    decide +kernel
  have hPi : (P : Subgroup G).index = 5 := by
    have h := (P : Subgroup G).card_mul_index
    rw [hP, hG] at h
    omega
  have hQi : (Q : Subgroup G).index = 3 := by
    have h := (Q : Subgroup G).card_mul_index
    rw [hQ, hG] at h
    omega
  have hPN : (P : Subgroup G).Normal := by
    have hd := P.card_dvd_index
    rw [hPi] at hd
    have hc : Nat.card (Sylow 3 G) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_five).mp hd with h | h
      · exact h
      · have hm := card_sylow_modEq_one 3 G
        rw [h] at hm
        exact ((by decide : ¬ (5 ≡ 1 [MOD 3])) hm).elim
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact P.normal_of_subsingleton
  have hQN : (Q : Subgroup G).Normal := by
    have hd := Q.card_dvd_index
    rw [hQi] at hd
    have hc : Nat.card (Sylow 5 G) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
      · exact h
      · have hm := card_sylow_modEq_one 5 G
        rw [h] at hm
        exact ((by decide : ¬ (3 ≡ 1 [MOD 5])) hm).elim
    let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Q.normal_of_subsingleton
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Q) 5 (by rw [hQ])
  have hd : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    Subgroup.disjoint_of_coprime_natCard (by rw [hP, hQ]; decide)
  have hc : Commute (x : G) (y : G) :=
    Subgroup.commute_of_normal_of_disjoint (P : Subgroup G) (Q : Subgroup G)
      hPN hQN hd (x : G) (y : G) x.property y.property
  have hx' : orderOf (x : G) = 3 := (Subgroup.orderOf_coe x).trans hx
  have hy' : orderOf (y : G) = 5 := (Subgroup.orderOf_coe y).trans hy
  have hxy : orderOf ((x : G) * (y : G)) = Nat.card G := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx', hy']; decide), hx', hy', hG]
  exact isCyclic_of_orderOf_eq_card _ hxy

/-- Every group of order fifteen is abelian. -/
theorem isMulCommutative_of_card_fifteen {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 15) : IsMulCommutative G := by
  let : IsCyclic G := isCyclic_of_card_fifteen hG
  exact IsCyclic.isMulCommutative

end Erdos1160

/-- info: 'Erdos1160.isMulCommutative_of_card_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isMulCommutative_of_card_fifteen
