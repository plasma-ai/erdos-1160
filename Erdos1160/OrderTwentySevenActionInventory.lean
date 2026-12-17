module

public import Erdos1160.FixedPointFreeActionCodes
import Mathlib.Tactic.IntervalCases

@[expose] public section

open Equiv Subgroup Finset

namespace Erdos1160

/-- Bounds for actions of an order-27 group without singleton orbits. -/
def orderTwentySevenActionBudget : ℕ → ℕ
  | 0 => 1
  | 3 => 26
  | 6 => 6760
  | 9 => 5445440
  | 12 => 10035625600
  | 15 => 34384884934400
  | 18 => 190972544425062400
  | 21 => 1606041024080869376000
  | 24 => 19401555966063545257984000
  | 27 => 320730430720490354506342400000
  | _ => 0

private def orbitCost (n d : ℕ) : ℕ :=
  if d ≤ n then (n-1).descFactorial (d-1) * orderTwentySevenActionBudget (n-d) else 0

private theorem budget_recurrence {n : ℕ} (hn : n ≤ 27) (h₀ : 0 < n) :
    13 * orbitCost n 3 + 13 * orbitCost n 9 + orbitCost n 27 ≤ orderTwentySevenActionBudget n := by
  have ht : ∀ i : Fin 28, 0 < i.val → 13 * orbitCost i 3 + 13 * orbitCost i 9 + orbitCost i 27 ≤
      orderTwentySevenActionBudget i := by decide +kernel
  exact ht ⟨n, by omega⟩ h₀

set_option maxHeartbeats 1500000 in
theorem card_noFixedAction_of_order_twenty_seven_le (P : Type) [Group P] [Finite P] (hp : Nat.card P = 27)
    (X : Type) [Finite X] (hX : Nat.card X ≤ 27) :
    Nat.card (NoFixedAction P X) ≤ orderTwentySevenActionBudget (Nat.card X) := by
  classical
  let : Finite (Subgroup P) := Finite.of_injective (fun H : Subgroup P => (H : Set P)) SetLike.coe_injective
  suffices ∀ n ≤ 27, ∀ (Y : Type) [Finite Y], Nat.card Y = n → Nat.card (NoFixedAction P Y) ≤ orderTwentySevenActionBudget n by
    exact this _ hX X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h27 Y inst hY
    by_cases hzero : n = 0
    · let : IsEmpty Y := Finite.card_eq_zero_iff.mp (hY.trans hzero)
      have hs : Subsingleton (NoFixedAction P Y) := ⟨fun a b => Subtype.ext (MonoidHom.ext fun g => Equiv.ext fun y => isEmptyElim y)⟩
      exact hzero ▸ Finite.card_le_one_iff_subsingleton.mpr hs
    let : Nonempty Y := (Nat.card_pos_iff.mp (hY ▸ (by omega : 0 < n))).1
    let y : Y := Classical.choice inferInstance
    let I := {H : Subgroup P // 1 < H.index ∧ H.index ≤ Nat.card Y}
    let : Fintype I := Fintype.ofFinite _
    let D (i : I) := Σ f : PointedCosetEmbedding i.val y, NoFixedAction P ((Set.range f.val)ᶜ : Set Y)
    have hD (i : I) : Nat.card (D i) ≤ orbitCost n i.val.index := by
      let : Fintype (PointedCosetEmbedding i.val y) := Fintype.ofFinite _
      have hm (f : PointedCosetEmbedding i.val y) : Nat.card ((Set.range f.val)ᶜ : Set Y) = n - i.val.index := by
        have hsum := Set.ncard_compl_add_ncard (Set.range f.val)
        rw [Set.ncard_range_of_injective f.val.injective, ← index_eq_card] at hsum
        change (Set.range f.val)ᶜ.ncard = n - i.val.index
        omega
      have ht : 1 < i.val.index := i.property.1
      have hi : i.val.index ≤ n := hY ▸ i.property.2
      calc
        _ = ∑ f : PointedCosetEmbedding i.val y, Nat.card (NoFixedAction P ((Set.range f.val)ᶜ : Set Y)) := Nat.card_sigma
        _ ≤ ∑ _f : PointedCosetEmbedding i.val y, orderTwentySevenActionBudget (n - i.val.index) :=
          sum_le_sum fun f _ => ih _ (by omega) (by omega) _ (hm f)
        _ = Nat.card (PointedCosetEmbedding i.val y) * orderTwentySevenActionBudget (n - i.val.index) := by simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by
          rw [orbitCost, ite_eq_left hi]
          exact Nat.mul_le_mul_right _ (hY ▸ card_pointedCosetEmbedding_le i.val y)
    let F (d : ℕ) := Finset.univ.filter fun i : I => i.val.index = d
    have hcount (d : ℕ) : (F d).card ≤ Nat.card {H : Subgroup P // H.index = d} := by
      let j (i : F d) : {H : Subgroup P // H.index = d} := ⟨i.val.val, (mem_filter.mp i.property).2⟩
      have hi : Function.Injective j := fun a b he => Subtype.ext (Subtype.ext (congrArg (fun u : {H : Subgroup P // H.index = d} => u.val) he))
      exact (Nat.card_eq_finsetCard _).symm.le.trans (Nat.card_le_card_of_injective j hi)
    have h3 := (hcount 3).trans (card_index_prime_subgroups_le (p := 3) (a := 3) Nat.prime_three hp (by decide +kernel))
    have h9 := (hcount 9).trans (card_index_nine_subgroups_of_order_twenty_seven_le P hp)
    have hH27 (H : {H : Subgroup P // H.index = 27}) : H.val = ⊥ := by
      have h := H.val.card_mul_index
      rw [hp, H.property] at h
      exact H.val.eq_bot_of_card_eq (by omega)
    have hlast := (hcount 27).trans (Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b => Subtype.ext ((hH27 a).trans (hH27 b).symm)⟩)
    have hpart (i : I) : i.val.index = 3 ∨ i.val.index = 9 ∨ i.val.index = 27 := by
      have ht : ∀ d ∈ (27 : ℕ).divisors, 1 < d → d = 3 ∨ d = 9 ∨ d = 27 := by decide +kernel
      exact ht _ (Nat.mem_divisors.mpr ⟨hp ▸ i.val.index_dvd_card, by decide⟩) i.property.1
    have hpiece (i : I) : orbitCost n i.val.index = (if i.val.index = 3 then orbitCost n 3 else 0) +
        (if i.val.index = 9 then orbitCost n 9 else 0) + (if i.val.index = 27 then orbitCost n 27 else 0) := by
      rcases hpart i with h | h | h <;> simp [h]
    calc
      _ ≤ Nat.card (Σ i : I, D i) := card_noFixedAction_le_orbit_codes y
      _ = ∑ i : I, Nat.card (D i) := Nat.card_sigma
      _ ≤ ∑ i : I, orbitCost n i.val.index := sum_le_sum fun i _ => hD i
      _ = (F 3).card * orbitCost n 3 + (F 9).card * orbitCost n 9 + (F 27).card * orbitCost n 27 := by
        simp_rw [hpiece, Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [F]
      _ ≤ 13 * orbitCost n 3 + 13 * orbitCost n 9 + 1 * orbitCost n 27 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h9)) (Nat.mul_le_mul_right _ hlast)
      _ ≤ _ := by rw [one_mul]; exact budget_recurrence h27 (by omega)

end Erdos1160
