module

public import Erdos1160.CyclicSylowInverseFusion
public import Erdos1160.Order3744ProperDivisors

/-!
# Fusion on the cyclic Sylow thirteen subgroup at order 3744
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order3744

/-- A nonsolvable group of order 3744 supplies the three cyclic Sylow inputs
to the order-thirteen character restriction. -/
theorem exists_generator_with_fusion (G : FiniteGrp.{0}) (hG : Nat.card G = 3744)
    (hn : ¬ Group.IsSolvable G) :
    ∃ x : G, orderOf x = 13 ∧
      (∀ a : ZMod 13, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 13) ∧
      (∀ a b : ZMod 13, a ≠ 0 → b ≠ 0 →
        (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : IsSimpleGroup G := isSimpleGroup_of_order3744_nonsolvable G hG hn
  let P : Sylow 13 G := default
  obtain ⟨hP, _, hN⟩ := order3744_sylow_thirteen G hG hn P
  exact exists_generator_with_inverse_sylow_fusion hn P hP (by simpa using hN)

end Erdos1160.Order3744
