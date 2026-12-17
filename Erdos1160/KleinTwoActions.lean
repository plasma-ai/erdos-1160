module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Actions of a group of order two on the Klein four group

Evaluation at a generator embeds the actions into the automorphisms whose
square is the identity. A finite certificate counts those automorphisms.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Two := Multiplicative (ZMod 2)
private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem card_klein_four_square_roots : Nat.card {f : MulAut Klein // f ^ 2 = 1} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- A cyclic group of order two has at most four actions on the Klein four group. -/
theorem card_klein_four_actions_of_cyclic_two_le_four :
    Nat.card (Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2 × ZMod 2))) ≤ 4 := by
  have hTwo : Nat.card Two = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Two)
  have hx2 : x ^ 2 = 1 := by simpa only [hTwo] using (pow_card_eq_one' (x := x))
  let encode (φ : Two →* MulAut Klein) : {f : MulAut Klein // f ^ 2 = 1} :=
    ⟨φ x, by rw [← map_pow, hx2, map_one]⟩
  rw [← card_klein_four_square_roots]
  refine Nat.card_le_card_of_injective encode ?_
  intro φ ψ h
  exact (MonoidHom.eq_iff_eq_on_generator (fun y => by rw [hx]; exact Subgroup.mem_top y) φ ψ).mpr
    (congrArg Subtype.val h)

/-- info: 'Erdos1160.card_klein_four_actions_of_cyclic_two_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_klein_four_actions_of_cyclic_two_le_four

end Erdos1160
