module

public import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Tactic.Group

/-!
# Swap values determined by Lang seed identities

The three members of a rotation orbit have the same square. The product
relation within an orbit determines one swap, and the relation across two
orbits determines a further swap.
-/

@[expose] public section

namespace Erdos1160

/-- If the first two rotation translates and their inverse product all
have the same square, the swap between the translates is determined. -/
theorem lang_pair_swap_eq {G : Type*} [Group G] {x z q d : G}
    (hx : x ^ 2 = q) (hz : z ^ 2 = q) (hinv : ((x * z)⁻¹) ^ 2 = q)
    (hd : z * x = d * (x * z)) (hcomm : Commute x d) :
    d = q⁻¹ ^ 3 := by
  have hprod : (x * z) ^ 2 = d * (q * q) := calc
    (x * z) ^ 2 = x * (z * x) * z := by simp only [pow_two, mul_assoc]
    _ = x * (d * (x * z)) * z := by rw [hd]
    _ = (x * d) * (x * (z * z)) := by group
    _ = (d * x) * (x * (z * z)) := by rw [hcomm.eq]
    _ = d * (x ^ 2 * z ^ 2) := by simp only [pow_two, mul_assoc]
    _ = d * (q * q) := by rw [hx, hz]
  have hsq : (x * z) ^ 2 = q⁻¹ := calc
    (x * z) ^ 2 = (((x * z)⁻¹) ^ 2)⁻¹ := by rw [inv_pow, inv_inv]
    _ = q⁻¹ := by rw [hinv]
  calc
    d = (d * (q * q)) * (q * q)⁻¹ := by group
    _ = q⁻¹ * (q * q)⁻¹ := by rw [← hprod, hsq]
    _ = q⁻¹ ^ 3 := by group

/-- The swaps with the translate `u` and inverse product `(y * u)⁻¹`
determine the swap with `y`. -/
theorem lang_cross_swap_eq {G : Type*} [Group G] {y z u b c : G}
    (hb : u * z = b * (z * u)) (hc : (y * u)⁻¹ * z = c * (z * (y * u)⁻¹))
    (hby : Commute y b) (hcyu : Commute (y * u) c) :
    y * z = (b⁻¹ * c⁻¹) * (z * y) := by
  have hb' : (y * u) * z = b * ((y * z) * u) := calc
    (y * u) * z = y * (u * z) := mul_assoc _ _ _
    _ = y * (b * (z * u)) := by rw [hb]
    _ = (y * b) * (z * u) := by group
    _ = (b * y) * (z * u) := by rw [hby.eq]
    _ = b * ((y * z) * u) := by group
  have hconj : z * (y * u) = c * ((y * u) * z) := calc
    z * (y * u) = (y * u) * ((y * u)⁻¹ * z) * (y * u) := by group
    _ = (y * u) * (c * (z * (y * u)⁻¹)) * (y * u) := by rw [hc]
    _ = ((y * u) * c) * z := by group
    _ = c * ((y * u) * z) := by rw [hcyu.eq, mul_assoc]
  have hc' : (y * u) * z = c⁻¹ * (z * (y * u)) := calc
    (y * u) * z = c⁻¹ * (c * ((y * u) * z)) := by group
    _ = c⁻¹ * (z * (y * u)) := by rw [← hconj]
  calc
    y * z = b⁻¹ * (b * ((y * z) * u)) * u⁻¹ := by group
    _ = b⁻¹ * ((y * u) * z) * u⁻¹ := by rw [hb']
    _ = b⁻¹ * (c⁻¹ * (z * (y * u))) * u⁻¹ := by rw [hc']
    _ = (b⁻¹ * c⁻¹) * (z * y) := by group

end Erdos1160

/-- info: 'Erdos1160.lang_pair_swap_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lang_pair_swap_eq

/-- info: 'Erdos1160.lang_cross_swap_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lang_cross_swap_eq
