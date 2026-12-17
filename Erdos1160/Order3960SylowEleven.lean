module

public import Erdos1160.Order3960SimpleDivisors
public import Mathlib.GroupTheory.Sylow

import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order1040SylowFixedPoints

/-!
# The Sylow eleven count at order 3960
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A nonsolvable simple group of order 3960 has 45 Sylow elevens, each with normalizer 88. -/
theorem order3960_simple_sylow_eleven (G : FiniteGrp.{0}) [IsSimpleGroup G] [Fact (Nat.Prime 11)]
    (hG : Nat.card G = 3960) (hn : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ Nat.card (Sylow 11 G) = 45 ∧ Nat.card (normalizer (P : Set G)) = 88 := by
  classical
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 360 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 360) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 360 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d ∈ (360 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 ∨ d = 12 ∨ d = 45 := by decide +kernel
  have h := (htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
    (card_sylow_modEq_one 11 G)).resolve_left (false_of_unique_prime_sylow hn P (hP P).1)
  have h45 := h.resolve_left fun h12 => by
    let X := Sylow 11 G
    let : Fintype X := Fintype.ofFinite X
    exact not_injective_perm_twelve_of_card_3960 hG (Nat.card_eq_fintype_card.symm.trans h12)
      (MulAction.toPermHom G X) (simple_sylow_action_injective (fun Q => (hP Q).1) (by rw [h12]; decide))
  have hm := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, h45, hG] at hm
  exact ⟨(hP P).1, h45, by omega⟩

end Erdos1160
