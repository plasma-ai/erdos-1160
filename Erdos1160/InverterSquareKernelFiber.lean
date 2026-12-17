module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Inverter lifts with prescribed square

Fix the image and the square of an inverter. If the kernel is of exponent
at most two, the remaining choices are exactly its elements that commute
with both the rotation and the original inverter.
-/

@[expose] public section

namespace Erdos1160

/-- The fibre of the image and square of an inverter is a coset of the
simultaneous centralizer inside an exponent-two kernel. -/
theorem card_inverters_with_square_fiber_eq {G H : Type*} [Group G] [Group H]
    (f : G →* H) {a b : G} (hb : b * a = a⁻¹ * b)
    (hker : ∀ z ∈ f.ker, z ^ 2 = 1) :
    Nat.card {c : G // f c = f b ∧ c * a = a⁻¹ * c ∧ c ^ 2 = b ^ 2} =
      Nat.card ((Subgroup.centralizer ({a, b} : Set G)).subgroupOf f.ker) := by
  let A := {c : G // f c = f b ∧ c * a = a⁻¹ * c ∧ c ^ 2 = b ^ 2}
  let C := (Subgroup.centralizer ({a, b} : Set G)).subgroupOf f.ker
  let encode (c : A) : C := by
    let z := b⁻¹ * c.val
    have hz : z ∈ f.ker := by
      change f (b⁻¹ * c.val) = 1
      rw [map_mul, map_inv, c.property.1, inv_mul_cancel]
    have hc : c.val = b * z := by simp [z]
    have hza : z * a = a * z := by
      apply mul_left_cancel (a := b)
      calc
        b * (z * a) = (b * z) * a := (mul_assoc _ _ _).symm
        _ = c.val * a := congrArg (· * a) hc.symm
        _ = a⁻¹ * c.val := c.property.2.1
        _ = b * (a * z) := by rw [hc, ← mul_assoc, ← hb, mul_assoc]
    have hsq := c.property.2.2
    rw [hc] at hsq
    have hzb : b * z = z * b := calc
      _ = b⁻¹ * b ^ 2 * z := by
        rw [pow_two]
        group
      _ = b⁻¹ * (b * z) ^ 2 * z := by rw [hsq]
      _ = (z * b) * z ^ 2 := by
        simp only [pow_two]
        group
      _ = _ := by rw [hker z hz, mul_one]
    refine ⟨⟨z, hz⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hza.symm
    · rw [Set.mem_singleton_iff.mp hy]
      exact hzb
  let decode (z : C) : A := by
    have hz := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_subgroupOf.mp z.property)
    have hza := hz a (Set.mem_insert a _)
    have hzb : Commute b (z.val : G) := hz b (Set.mem_insert_of_mem _ (Set.mem_singleton b))
    refine ⟨b * z.val, ?_, ?_, ?_⟩
    · rw [map_mul, MonoidHom.mem_ker.mp z.val.property, mul_one]
    · rw [mul_assoc, ← hza, ← mul_assoc, hb, mul_assoc]
    · rw [hzb.mul_pow, hker _ z.val.property, mul_one]
  apply Nat.card_congr
  refine ⟨encode, decode, ?_, ?_⟩
  · intro c
    apply Subtype.ext
    change b * (b⁻¹ * c.val) = c.val
    simp
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change b⁻¹ * (b * (z.val : G)) = z.val
    simp

end Erdos1160

/-- info: 'Erdos1160.card_inverters_with_square_fiber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_inverters_with_square_fiber_eq
