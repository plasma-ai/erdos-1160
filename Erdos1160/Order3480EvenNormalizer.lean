module

public import Erdos1160.Order792Sylow
import Mathlib.GroupTheory.Perm.Fin

/-!
# The even normalizer of a 29-cycle on 30 letters

Multiplication by two permutes the nonzero residues modulo 29 in a
single cycle of length 28. It conjugates translation by one to its square.
-/

public section

open Equiv

namespace Erdos1160

private def twentyNineCycle : Perm (Fin 30) := Fin.cycleRange 28

private def twentyNineMultiplier : Perm (Fin 30) :=
  swap 1 2 * swap 2 4 * swap 4 8 * swap 8 16 * swap 16 3 * swap 3 6 *
  swap 6 12 * swap 12 24 * swap 24 19 * swap 19 9 * swap 9 18 * swap 18 7 *
  swap 7 14 * swap 14 28 * swap 28 27 * swap 27 25 * swap 25 21 * swap 21 13 *
  swap 13 26 * swap 26 23 * swap 23 17 * swap 17 5 * swap 5 10 * swap 10 20 *
  swap 20 11 * swap 11 22 * swap 22 15

private theorem twentyNineCycle_order : orderOf twentyNineCycle = 29 := by
  let : Fact (Nat.Prime 29) := ⟨(by decide : Nat.Prime 29)⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

private theorem twentyNineMultiplier_conj : twentyNineMultiplier * twentyNineCycle * twentyNineMultiplier⁻¹ = twentyNineCycle ^ 2 := by
  apply Perm.ext
  decide +kernel

private theorem twentyNineMultiplier_sign : Perm.sign twentyNineMultiplier = -1 := by
  simp [twentyNineMultiplier, map_mul]

private theorem cycleType_order_twenty_nine (x : Perm (Fin 30)) (hx : orderOf x = 29) : x.cycleType = {29} := by
  have hcycle := Perm.isCycle_of_prime_order' (σ := x) (hx.symm ▸ (by decide : Nat.Prime 29)) (by
    rw [hx, Fintype.card_fin]
    decide)
  rw [hcycle.cycleType, ← hcycle.orderOf, hx]

/-- The normalizer of a subgroup of order 29 on 30 letters contains an odd permutation. -/
private theorem exists_odd_mem_normalizer_order_twenty_nine_perm_thirty (C : Subgroup (Perm (Fin 30)))
    (hC : Nat.card C = 29) : ∃ r : Perm (Fin 30), r ∈ Subgroup.normalizer (C : Set (Perm (Fin 30))) ∧
      Perm.sign r = -1 := by
  let : Fact (Nat.Prime 29) := ⟨(by decide : Nat.Prime 29)⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 29 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Perm (Fin 30)) = 29 := (Subgroup.orderOf_coe x).trans hx
  have hgen : Subgroup.zpowers (x : Perm (Fin 30)) = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property) <| by
      rw [Nat.card_zpowers, hx', hC]
  have hconj : IsConj twentyNineCycle (x : Perm (Fin 30)) := Perm.isConj_iff_cycleType_eq.mpr
    ((cycleType_order_twenty_nine twentyNineCycle twentyNineCycle_order).trans (cycleType_order_twenty_nine _ hx').symm)
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hu' : (MulAut.conj u) twentyNineCycle = (x : Perm (Fin 30)) := hu
  let r := (MulAut.conj u) twentyNineMultiplier
  have hrx : r * (x : Perm (Fin 30)) * r⁻¹ = (x : Perm (Fin 30)) ^ 2 := by
    simpa only [map_mul, map_inv, map_pow, r, hu'] using congrArg (MulAut.conj u) twentyNineMultiplier_conj
  refine ⟨r, ?_, ?_⟩
  · apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    rw [← hgen, MonoidHom.map_zpowers]
    change Subgroup.zpowers (r * (x : Perm (Fin 30)) * r⁻¹) = Subgroup.zpowers (x : Perm (Fin 30))
    rw [hrx]
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, hx']
    decide
  · simp [r, MulAut.conj_apply, twentyNineMultiplier_sign, mul_assoc]

/-- The even normalizer of a 29-cycle has order dividing 406. -/
theorem card_even_normalizer_order_twenty_nine_perm_thirty_dvd (C : Subgroup (Perm (Fin 30)))
    (hC : Nat.card C = 29) :
    Nat.card (Perm.sign.comp (Subgroup.normalizer (C : Set (Perm (Fin 30)))).subtype).ker ∣ 406 := by
  let N := Subgroup.normalizer (C : Set (Perm (Fin 30)))
  let s := Perm.sign.comp N.subtype
  obtain ⟨r, hr, hsign⟩ := exists_odd_mem_normalizer_order_twenty_nine_perm_thirty C hC
  have hs : Function.Surjective s := by
    intro a
    rcases Int.units_eq_one_or a with ha | ha
    · exact ⟨1, (map_one s).trans ha.symm⟩
    · exact ⟨⟨r, hr⟩, hsign.trans ha.symm⟩
  have htwo : Nat.card s.range = 2 := by
    rw [MonoidHom.range_eq_top.mpr hs, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units_int]
  have hN := card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 29) (Fintype.card_fin 30) C hC
  change Nat.card N ∣ 812 at hN
  rw [← Subgroup.card_ker_mul_card_range s, htwo] at hN
  exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp hN

end Erdos1160
