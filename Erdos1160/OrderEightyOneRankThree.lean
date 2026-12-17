module

public import Erdos1160.OrderEightyOneAbelianLifts
import Mathlib.GroupTheory.OrderOfElement

/-!
# Central charts for elementary abelian quotients of order twenty-seven

The three coordinate lifts can be reordered to put a noncommuting pair first.
Its commutator then generates the central kernel and gives first coefficient one.
-/

@[expose] public section

namespace Erdos1160

local notation "V" => Multiplicative (Fin 3 → ZMod 3)
local notation "C" => Multiplicative (ZMod 3)

private def coordinateVector (i : Fin 3) : Fin 3 → ZMod 3 :=
  fun j => if j = i then 1 else 0

private def quotientCoordinates (σ : Equiv.Perm (Fin 3)) : V ≃* C × C × C where
  toFun v := (Multiplicative.ofAdd (v.toAdd (σ 0)), Multiplicative.ofAdd (v.toAdd (σ 1)),
    Multiplicative.ofAdd (v.toAdd (σ 2)))
  invFun u := Multiplicative.ofAdd fun i => ![u.1.toAdd, u.2.1.toAdd, u.2.2.toAdd] (σ.symm i)
  left_inv v := by
    apply Multiplicative.toAdd.injective
    funext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    change ![v.toAdd (σ 0), v.toAdd (σ 1), v.toAdd (σ 2)] (σ.symm (σ i)) = v.toAdd (σ i)
    rw [σ.symm_apply_apply]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl <;> rfl
  right_inv u := by
    have h (i : Fin 3) : σ.symm (σ i) = i := σ.symm_apply_apply i
    apply Prod.ext
    · change Multiplicative.ofAdd (![u.1.toAdd, u.2.1.toAdd, u.2.2.toAdd] (σ.symm (σ 0))) = u.1
      rw [h]
      rfl
    · apply Prod.ext
      · change Multiplicative.ofAdd (![u.1.toAdd, u.2.1.toAdd, u.2.2.toAdd] (σ.symm (σ 1))) = u.2.1
        rw [h]
        rfl
      · change Multiplicative.ofAdd (![u.1.toAdd, u.2.1.toAdd, u.2.2.toAdd] (σ.symm (σ 2))) = u.2.2
        rw [h]
        rfl
  map_mul' _ _ := rfl

private abbrev generator : C := Multiplicative.ofAdd (1 : ZMod 3)

private theorem rank_three_word_bijective {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (π : G →* V) (l : Fin 3 → G) (z : G)
    (hker : π.ker = Subgroup.zpowers z) (hz : orderOf z = 3)
    (hl : ∀ i, π (l i) = Multiplicative.ofAdd (coordinateVector i)) (σ : Equiv.Perm (Fin 3)) :
    Function.Bijective (fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      l (σ 0) ^ (t.1 : ℕ) * l (σ 1) ^ (t.2.1 : ℕ) * l (σ 2) ^ (t.2.2.1 : ℕ) *
        z ^ (t.2.2.2 : ℕ)) := by
  let e := quotientCoordinates σ
  let ρ := e.toMonoidHom.comp π
  have hρ : ρ.ker = Subgroup.zpowers z := by
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, hker]
  apply order81_chart_word_bijective hG ρ _ _ _ z hρ hz
  · change e (π (l (σ 0))) = (generator, 1, 1)
    simp [hl, e, quotientCoordinates, coordinateVector, σ.injective.eq_iff]
  · change e (π (l (σ 1))) = (1, generator, 1)
    simp [hl, e, quotientCoordinates, coordinateVector, σ.injective.eq_iff]
  · change e (π (l (σ 2))) = (1, 1, generator)
    simp [hl, e, quotientCoordinates, coordinateVector, σ.injective.eq_iff]

private theorem cube_coefficient {G : Type} [Group G] (π : G →* V) {z : G}
    (hz : orderOf z = 3) (hker : π.ker = Subgroup.zpowers z) (x : G) :
    ∃ a : Fin 3, x ^ 3 = z ^ (a : ℕ) := by
  have hc : (π x) ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    change (3 : ℕ) • (π x).toAdd = 0
    funext i
    simp [Pi.smul_apply, nsmul_eq_mul, show (3 : ZMod 3) = 0 by decide]
  obtain ⟨a, ha⟩ := order81_exists_zpowers_three_word hz (order81_pow_mem_chart_kernel hker hc)
  exact ⟨a, ha.symm⟩

/-- Reorder elementary abelian quotient coordinates so the first commutator is
a generator of the kernel whenever the lifts do not all commute. -/
theorem order81_elementary_quotient_chart_exists {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (z : G) (π : G →* V)
    (hz : ∀ t, Commute z t) (horder : orderOf z = 3)
    (hπ : Function.Surjective π) (hker : π.ker = Subgroup.zpowers z) :
    (∃ a b c, Order81CentralChart G 3 3 3 a b c 0 0 0) ∨
      (∃ a b c e f, Order81CentralChart G 3 3 3 a b c 1 e f) := by
  classical
  choose l hl using fun i : Fin 3 => hπ (Multiplicative.ofAdd (coordinateVector i))
  have hnon (σ : Equiv.Perm (Fin 3)) (hnc : ¬ Commute (l (σ 1)) (l (σ 0))) :
      ∃ a b c e f, Order81CentralChart G 3 3 3 a b c 1 e f := by
    let x := l (σ 0)
    let y := l (σ 1)
    let w := l (σ 2)
    let q := y * x * (x * y)⁻¹
    have hqker : q ∈ π.ker := by
      rw [MonoidHom.mem_ker]
      change π (y * x * (x * y)⁻¹) = 1
      rw [map_mul, map_inv, map_mul, map_mul, mul_comm (π y) (π x), mul_inv_cancel]
    obtain ⟨j, hj⟩ := order81_exists_zpowers_three_word horder (hker ▸ hqker)
    have hqcentral (t : G) : Commute q t := hj ▸ (hz t).pow_left (j : ℕ)
    have hyx : y * x = q * x * y := by simp [q, mul_assoc]
    have hqne : q ≠ 1 := by
      intro h
      apply hnc
      change y * x = x * y
      simpa only [h, one_mul] using hyx
    have hz3 : z ^ 3 = 1 := horder ▸ pow_orderOf_eq_one z
    have hq3 : q ^ 3 = 1 := by rw [← hj, ← pow_mul, Nat.mul_comm, pow_mul, hz3, one_pow]
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hqo : orderOf q = 3 := orderOf_eq_prime hq3 hqne
    have hqpow : π.ker = Subgroup.zpowers q := by
      symm
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hqker)
      rw [Nat.card_zpowers, hqo, hker, Nat.card_zpowers, horder]
    obtain ⟨a, ha⟩ := cube_coefficient π hqo hqpow x
    obtain ⟨b, hb⟩ := cube_coefficient π hqo hqpow y
    obtain ⟨c, hc⟩ := cube_coefficient π hqo hqpow w
    obtain ⟨e, he⟩ := order81_commutation_chart_parameter hqpow hqo x w
    obtain ⟨f, hf⟩ := order81_commutation_chart_parameter hqpow hqo y w
    exact ⟨a, b, c, e, f, x, y, w, q, hqcentral, hqo, ha, hb, hc,
      by simpa only [Fin.val_one, pow_one] using hyx, he, hf,
      rank_three_word_bijective hG π l q hqpow hqo hl σ⟩
  by_cases h10 : Commute (l 1) (l 0)
  · by_cases h20 : Commute (l 2) (l 0)
    · by_cases h21 : Commute (l 2) (l 1)
      · left
        obtain ⟨a, ha⟩ := cube_coefficient π horder hker (l 0)
        obtain ⟨b, hb⟩ := cube_coefficient π horder hker (l 1)
        obtain ⟨c, hc⟩ := cube_coefficient π horder hker (l 2)
        exact ⟨a, b, c, l 0, l 1, l 2, z, hz, horder, ha, hb, hc,
          by simpa using h10.eq, by simpa using h20.eq, by simpa using h21.eq,
          rank_three_word_bijective hG π l z hker horder hl (Equiv.refl _)⟩
      · right
        apply hnon (Equiv.swap 0 2)
        intro h
        have hh : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
        rw [hh, Equiv.swap_apply_left] at h
        exact h21 h.symm
    · right
      apply hnon (Equiv.swap 1 2)
      intro h
      have hh : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      rw [hh, Equiv.swap_apply_left] at h
      exact h20 h
  · exact Or.inr (hnon (Equiv.refl _) h10)

end Erdos1160

/--
info: 'Erdos1160.order81_elementary_quotient_chart_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order81_elementary_quotient_chart_exists
