module

public import Erdos1160.Order7920FixedSylow
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The excluded index-thirteen action at order 29120 -/

public section

open MulAction Subgroup

namespace Erdos1160

/-- A Sylow seven subgroup in a faithful degree-thirteen action would fix
six points. Its normalizer is transitive on those points. -/
theorem order29120_index_ne_thirteen {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 29120) (H : Subgroup G) : H.index ≠ 13 := by
  intro hi
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let Q : Sylow 7 G := default
  let X := G ⧸ H
  have hX : Nat.card X = 13 := H.index_eq_card.symm.trans hi
  have hQcard : Nat.card Q = 7 := by
    simpa only [pow_one] using
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 4160) hG (by decide)).1
  have hH : H ≠ ⊤ := by
    intro htop
    simp [htop] at hi
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hH (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hproper : fixedPoints Q X ⊂ Set.univ := by
    apply Set.ssubset_univ_iff.mpr
    intro hall
    have hle : Q.toSubgroup ≤ (⊥ : Subgroup G) := by
      intro g hg
      have he : toPermHom G X g = 1 := Equiv.ext (fun x =>
        mem_fixedPoints.mp (hall.symm ▸ Set.mem_univ x) (⟨g, hg⟩ : Q))
      exact hcore ▸ H.normalCore_eq_ker.symm ▸ MonoidHom.mem_ker.mpr he
    have hone : Nat.card Q = 1 := Q.toSubgroup.card_eq_one.mpr (bot_unique hle)
    rw [hQcard] at hone
    omega
  have hlt : Nat.card (fixedPoints Q X) < Nat.card X := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard hproper
  have hmod := Q.isPGroup'.card_modEq_card_fixedPoints X
  change Nat.card X % 7 = Nat.card (fixedPoints Q X) % 7 at hmod
  rw [hX] at hlt hmod
  have hf : Nat.card (fixedPoints Q X) = 6 := by omega
  obtain ⟨x, hx⟩ := Q.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card X (by rw [hX]; decide)
  have hdiv := (Order7920.fixedPoints_card_dvd_normalizer Q x hx).trans
    (normalizer (Q : Set G)).card_subgroup_dvd_card
  rw [hf, hG] at hdiv
  exact (by decide : ¬ 6 ∣ (29120 : ℕ)) hdiv

end Erdos1160

/-- info: 'Erdos1160.order29120_index_ne_thirteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order29120_index_ne_thirteen
