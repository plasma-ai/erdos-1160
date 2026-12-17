module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Counting inversions through a homomorphism

Two automorphisms inverting the same element and having the same image
differ by an element of the kernel that centralizes the element.
-/

@[expose] public section

namespace Erdos1160

/-- Count inverters with involutive images by the inverters in the target
and the centralizing elements in the kernel. -/
theorem card_inverters_le_of_hom {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (a : G) :
    Nat.card {b : G // f b ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤
      Nat.card {b : H // b ^ 2 = 1 ∧ b * f a = (f a)⁻¹ * b} *
        Nat.card ((Subgroup.centralizer ({a} : Set G)).subgroupOf f.ker) := by
  classical
  let A := {b : G // f b ^ 2 = 1 ∧ b * a = a⁻¹ * b}
  let B := {b : H // b ^ 2 = 1 ∧ b * f a = (f a)⁻¹ * b}
  let C := (Subgroup.centralizer ({a} : Set G)).subgroupOf f.ker
  let q (b : A) : B := ⟨f b, b.property.1, by
    simpa only [map_mul, map_inv] using congrArg f b.property.2⟩
  let X := Set.range q
  let r (b : A) : X := ⟨q b, b, rfl⟩
  have hr (x : X) : ∃ b : A, q b = x.val := x.property
  choose s hs using hr
  let z (b : A) : G := (s (r b)).val⁻¹ * b.val
  have hz (b : A) : f (z b) = 1 := by
    have he : f (s (r b)).val = f b := congrArg Subtype.val (hs (r b))
    change f ((s (r b)).val⁻¹ * b.val) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hzc (b : A) : z b ∈ Subgroup.centralizer ({a} : Set G) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    have hc := (s (r b)).property.2
    have hcom : (s (r b)).val⁻¹ * a⁻¹ = a * (s (r b)).val⁻¹ := by
      calc
        _ = (s (r b)).val⁻¹ * (a⁻¹ * (s (r b)).val) * (s (r b)).val⁻¹ := by group
        _ = _ := by rw [← hc]; group
    change ((s (r b)).val⁻¹ * b.val) * a = a * ((s (r b)).val⁻¹ * b.val)
    rw [mul_assoc, b.property.2, ← mul_assoc, hcom, mul_assoc]
  let encode (b : A) : X × C := (r b, ⟨⟨z b, hz b⟩, hzc b⟩)
  have hinj : Function.Injective encode := by
    intro b d h
    have hr' : r b = r d := congrArg Prod.fst h
    have hz' : z b = z d := congrArg (fun v : X × C => (v.2.val : G)) h
    change (s (r b)).val⁻¹ * b.val = (s (r d)).val⁻¹ * d.val at hz'
    rw [hr', mul_right_inj] at hz'
    exact Subtype.ext hz'
  change Nat.card A ≤ Nat.card B * Nat.card C
  calc
    _ ≤ Nat.card (X × C) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card X * Nat.card C := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/--
info: 'Erdos1160.card_inverters_le_of_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_inverters_le_of_hom

end Erdos1160
