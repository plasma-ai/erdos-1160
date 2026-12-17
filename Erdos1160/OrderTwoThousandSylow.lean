module

public import Erdos1160.SylowCore

/-!
# Sylow structure at order two thousand
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Subgroup
open scoped IsMulCommutative

private theorem commute_of_small_five_group_action {H A : Type*} [Group H] [Finite H]
    [Finite A] [MulAction H A] (hH : IsPGroup 5 H) (hA : Nat.card A ≤ 16)
    (x y : H) (a : A) : (x * y) • a = (y * x) • a := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let O := MulAction.orbit H a
  obtain ⟨b, hb⟩ := hH.card_orbit a
  have hOcard : Nat.card O ≤ Nat.card A :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hb' : b ≤ 1 := by
    by_contra! h
    have hh : 25 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ b by omega)
    change Nat.card O = 5 ^ b at hb
    omega
  have hO : Nat.card O = 1 ∨ Nat.card O = 5 := by
    have h : b = 0 ∨ b = 1 := by omega
    rcases h with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr (hb.trans (by decide))
  let f := MulAction.toPermHom H O
  have hR : IsPGroup 5 f.range := hH.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨m, hm⟩ := hR.exists_card_eq
  have hDvd : Nat.card f.range ∣ (Nat.card O).factorial := by
    rw [← Nat.card_perm]
    exact f.range.card_subgroup_dvd_card
  have hm' : m ≤ 1 := by
    by_contra! h
    have hh : 25 ∣ Nat.card f.range := hm.symm ▸ pow_dvd_pow 5 (show 2 ≤ m by omega)
    have hd := hh.trans hDvd
    rcases hO with hO | hO
    · rw [hO] at hd
      exact (by decide : ¬ 25 ∣ (1 : ℕ).factorial) hd
    · rw [hO] at hd
      exact (by decide : ¬ 25 ∣ (5 : ℕ).factorial) hd
  let : IsCyclic f.range := by
    apply isCyclic_of_card_dvd_prime (p := 5)
    rw [hm, ← pow_one 5]
    exact pow_dvd_pow 5 hm'
  let X : f.range := ⟨f x, x, rfl⟩
  let Y : f.range := ⟨f y, y, rfl⟩
  have hxy : f x * f y = f y * f x := congrArg Subtype.val (mul_comm X Y)
  let aO : O := ⟨a, MulAction.mem_orbit_self a⟩
  have he : f (x * y) aO = f (y * x) aO := by rw [map_mul, map_mul, hxy]
  exact congrArg Subtype.val he

/-- At order 2000 the number of Sylow five subgroups is one or sixteen. -/
theorem card_sylow_five_of_card_two_thousand {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (P : Sylow 5 G) (hG : Nat.card G = 2000) :
    Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 16 := by
  have hI := (sylow_card_index_of_card_eq_prime_pow_mul (a := 3) (k := 16) P hG (by decide)).2
  have hd := P.card_dvd_index
  rw [hI] at hd
  have hmod : Nat.card (Sylow 5 G) % 5 = 1 := card_sylow_modEq_one 5 G
  have hle := Nat.le_of_dvd (by decide : 0 < 16) hd
  have h6 : Nat.card (Sylow 5 G) ≠ 6 := fun h => (by decide : ¬ 6 ∣ 16) (h ▸ hd)
  have h11 : Nat.card (Sylow 5 G) ≠ 11 := fun h => (by decide : ¬ 11 ∣ 16) (h ▸ hd)
  omega

end Erdos1160
