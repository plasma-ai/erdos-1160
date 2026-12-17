module

public import Erdos1160.Order5040CharacterArithmetic
public import Erdos1160.Order5040SupportedRows

@[expose] public section

namespace Erdos1160.Order5040

theorem false_of_seven_column {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 5040) (hns : ¬ Group.IsSolvable G) (x t : G)
    (hx : orderOf x = 7) (ht : orderOf t = 2)
    (hf : ∀ a : ZMod 7, a ≠ 0 → IsConj x (x ^ a.val))
    (hxC : Nat.card (Subgroup.centralizer ({x} : Set G)) = 7)
    (hdiv : Nat.card (Subgroup.centralizer ({t} : Set G)) ∣ 720)
    (h₆ : 6 ∣ Nat.card (Subgroup.centralizer ({t} : Set G)))
    (h₇₀ : Nat.card (Subgroup.centralizer ({t} : Set G)) ≤ 70)
    (hpair : MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
      (ConjClasses.mk x) = 7) : False := by
  obtain ⟨R, hr, hw, hdw, hd, h₄₉, hwb, hb, hcoef, hn⟩ :=
    exists_supported_rows hG hns x t hx ht hf hxC hpair
  obtain ⟨hfull, h₁₆⟩ := order5040_trace_table _ R hdiv h₆ Nat.card_pos h₇₀
    hr hw hdw hd h₄₉ hwb hb hcoef
  exact hn hfull h₁₆

end Erdos1160.Order5040

/-- info: 'Erdos1160.Order5040.false_of_seven_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order5040.false_of_seven_column
