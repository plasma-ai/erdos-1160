module

public import Erdos1160.TISylowCount
public import Erdos1160.TISylowOrbit
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Centralizers and solvability at odd part nine

When centralizers of order-three elements are 3-groups, the Sylow
3-subgroups intersect trivially in pairs. Their number is one modulo
nine.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

omit [Finite G] in
private theorem three_dvd_orderOf_of_dvd_nine {x : G} (hx : x ≠ 1)
    (hdiv : orderOf x ∣ 9) : 3 ∣ orderOf x := by
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).1
    (show orderOf x ∣ 3 ^ 2 from hdiv)
  have hpos : a ≠ 0 := by
    rintro rfl
    exact hx (orderOf_eq_one_iff.mp (by simpa using ha))
  rw [ha]
  exact dvd_pow_self 3 hpos

private theorem sylow_three_eq_of_mem_of_prime_centralizers
    (hSylow : ∀ P : Sylow 3 G, Nat.card P = 9)
    (hC : ∀ x : G, orderOf x = 3 → IsPGroup 3 (Subgroup.centralizer ({x} : Set G)))
    {P Q : Sylow 3 G} {x : G} (hx : x ≠ 1) (hP : x ∈ (P : Subgroup G))
    (hQ : x ∈ (Q : Subgroup G)) : P = Q := by
  have hdiv := three_dvd_orderOf_of_dvd_nine hx
    (hSylow P ▸ (P : Subgroup G).orderOf_dvd_natCard hP)
  let z := x ^ (orderOf x / 3)
  have hz : orderOf z = 3 := orderOf_pow_orderOf_div (orderOf_pos x).ne' hdiv
  obtain ⟨R, hR⟩ := (hC z hz).exists_le_sylow
  have hle (S : Sylow 3 G) (hxS : x ∈ (S : Subgroup G)) : (S : Subgroup G) ≤ R := by
    have hcomm : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq
      (show Nat.card S = 3 ^ 2 from hSylow S)
    intro y hy
    apply hR
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact congrArg Subtype.val (hcomm.is_comm.comm (⟨y, hy⟩ : S)
      (⟨z, (S : Subgroup G).pow_mem hxS _⟩ : S))
  have he (S : Sylow 3 G) (hxS : x ∈ (S : Subgroup G)) : S = R :=
    Sylow.ext (S.is_maximal' R.isPGroup' (hle S hxS)).symm
  exact (he P hP).trans (he Q hQ).symm

private theorem sylow_three_count_cases {b : ℕ} (hb : b ≤ 6)
    (hSylow : ∀ P : Sylow 3 G, Nat.card P = 9 ∧ P.index = 2 ^ b)
    (hC : ∀ x : G, orderOf x = 3 → IsPGroup 3 (Subgroup.centralizer ({x} : Set G))) :
    Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 2 ^ b := by
  let P : Sylow 3 G := default
  obtain ⟨r, hr, hcount⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    ((hSylow P).2 ▸ P.card_dvd_index)
  have hr6 : r ≤ 6 := hr.trans hb
  have hm := card_sylow_modEq_one_of_trivial_intersections P
    (sylow_three_eq_of_mem_of_prime_centralizers (fun S => (hSylow S).1) hC)
  rw [hcount, (hSylow P).1] at hm
  have hcases : r = 0 ∨ r = 6 := by
    interval_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num [Nat.ModEq] at hm
  rcases hcases with rfl | rfl
  · exact Or.inl hcount
  · exact Or.inr (hcount.trans (congrArg (2 ^ ·) (show 6 = b by omega)))

/-- The degree-nine order bound and 3-group centralizers force a normal
Sylow subgroup. -/
theorem isSolvable_of_card_two_pow_mul_nine_of_prime_centralizers {b : ℕ}
    (hb : b ≤ 6) (hG : Nat.card G = 2 ^ b * 9)
    (hC : ∀ x : G, orderOf x = 3 → IsPGroup 3 (Subgroup.centralizer ({x} : Set G))) :
    Group.IsSolvable G := by
  have hnd : ¬ 3 ∣ 2 ^ b := fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hSylow (P : Sylow 3 G) : Nat.card P = 9 ∧ P.index = 2 ^ b :=
    sylow_card_index_of_card_eq_prime_pow_mul P
      (show Nat.card G = 3 ^ 2 * 2 ^ b from hG.trans (mul_comm _ _)) hnd
  have hcard (P : Sylow 3 G) : Nat.card P = 9 := (hSylow P).1
  rcases sylow_three_count_cases hb hSylow hC with hcount | hcount
  · let P : Sylow 3 G := default
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hcount.le
    let : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    exact isSolvable_of_normal_sylow_of_index_eq_prime_pow P (hSylow P).2
  · let P : Sylow 2 G := default
    let : Subsingleton (Sylow 2 G) := subsingleton_sylow_of_card_sylow_eq_full_cofactor
      (q := 3) (b := 2) (by decide : 2 ≠ 3) hG hcount
      (sylow_three_eq_of_mem_of_prime_centralizers hcard hC)
    let : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    have hidx : P.index = 3 ^ 2 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P hG (by decide)).2
    exact isSolvable_of_normal_sylow_of_index_eq_prime_pow P hidx

end Erdos1160

/-- info: 'Erdos1160.isSolvable_of_card_two_pow_mul_nine_of_prime_centralizers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_card_two_pow_mul_nine_of_prime_centralizers
