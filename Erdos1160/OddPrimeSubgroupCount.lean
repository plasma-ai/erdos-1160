module

public import Erdos1160.IndexPrimeSubgroupMark
import Mathlib.GroupTheory.Sylow

/-!
# Counting subgroups of odd prime power order

At least half the ordered `a`-tuples generate a group of order `p^a` for
`p ≥ 3`. Indeed, a tuple that does not generate lies in an index-`p` subgroup,
and there are at most `p^a / (p - 1)` such subgroups. Distinct subgroups
of an ambient group have disjoint sets of generating tuples.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem card_generating_tuples_ge_half {p a : ℕ} (hp : p.Prime) (hodd : 3 ≤ p)
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = p ^ a) :
    (p ^ a) ^ a ≤ 2 * Nat.card {v : Fin a → G // closure (Set.range v) = ⊤} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  cases a with
  | zero =>
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by simp [hG])
    have : Nonempty {v : Fin 0 → G // closure (Set.range v) = ⊤} :=
      ⟨⟨fun _ => 1, Subsingleton.elim ..⟩⟩
    rw [pow_zero]
    exact Nat.mul_pos (by decide : 0 < 2) (Nat.card_pos_iff.mpr ⟨this, inferInstance⟩)
  | succ a =>
    let I := {H : Subgroup G // H.index = p}
    let : Fintype I := Fintype.ofFinite I
    let X := {v : Fin (a + 1) → G // closure (Set.range v) = ⊤}
    let Y := (H : I) × (Fin (a + 1) → H.val)
    let f : X ⊕ Y → Fin (a + 1) → G := Sum.elim Subtype.val (fun t i => t.2 i)
    have hf : Function.Surjective f := by
      intro v
      let U := closure (Set.range v)
      by_cases ht : U = ⊤
      · exact ⟨.inl ⟨v, ht⟩, rfl⟩
      have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr ht)).trans_eq (card_top.trans hG)
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (hG ▸ U.card_subgroup_dvd_card)
      rw [hb] at hlt
      have hba : b ≤ a := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt)
      obtain ⟨H, hc, hU⟩ := Sylow.exists_subgroup_card_pow_prime_le p
        (show p ^ a ∣ Nat.card G by rw [hG, pow_succ]; exact dvd_mul_right _ _) U hb hba
      have hi : H.index = p := by
        rw [index_eq_card_div, hc, hG, pow_succ', Nat.mul_div_cancel _ (pow_pos hp.pos _)]
      exact ⟨.inr ⟨⟨H, hi⟩, fun i => ⟨v i, hU (subset_closure ⟨i, rfl⟩)⟩⟩, rfl⟩
    have hsum := Nat.card_le_card_of_surjective f hf
    rw [Nat.card_fun, Nat.card_fin, hG, Nat.card_sum] at hsum
    have hi (H : I) : Nat.card H.val = p ^ a := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      simpa only [H.property, hG, pow_succ] using H.val.card_mul_index
    have hY : Nat.card Y = Nat.card I * (p ^ a) ^ (a + 1) := by
      rw [Nat.card_sigma]
      simp only [Nat.card_fun, Nat.card_fin, hi, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
        Nat.card_eq_fintype_card (α := I)]
    have hI : 2 * Nat.card I ≤ p ^ (a + 1) := calc
      _ ≤ (p - 1) * (p ^ (a + 1) / (p - 1)) := Nat.mul_le_mul (by omega)
        (card_index_prime_subgroups_le hp hG (hp.pow_minFac (by omega)))
      _ ≤ _ := Nat.mul_div_le _ _
    have hhalf := Nat.mul_le_mul_right ((p ^ a) ^ (a + 1)) hI
    rw [mul_assoc, ← hY, ← mul_pow, ← pow_succ'] at hhalf
    change (p ^ (a + 1)) ^ (a + 1) ≤ 2 * Nat.card X
    omega

/-- The number of subgroups of order `p^a` for an odd prime `p` is at most
twice the `a`th power of their index. -/
theorem card_subgroups_odd_prime_power_le {p a k : ℕ} (hp : p.Prime) (hodd : 3 ≤ p)
    (V : Type) [Group V] [Finite V] (hV : Nat.card V = p ^ a * k) :
    Nat.card {H : Subgroup V // Nat.card H = p ^ a} ≤ 2 * k ^ a := by
  classical
  let I := {H : Subgroup V // Nat.card H = p ^ a}
  let : Fintype I := Fintype.ofFinite I
  let T (H : I) := {v : Fin a → H.val // closure (Set.range v) = ⊤}
  let f (x : (H : I) × T H) (i : Fin a) : V := x.2.val i
  have hf (H : I) (v : T H) : closure (Set.range (f ⟨H, v⟩)) = H.val := by
    change closure (Set.range (H.val.subtype ∘ v.val)) = H.val
    rw [Set.range_comp, ← MonoidHom.map_closure, v.property, Subgroup.map_top, range_subtype]
  have hinj : Function.Injective f := by
    rintro ⟨H, v⟩ ⟨K, w⟩ he
    have hHK : H = K := Subtype.ext ((hf H v).symm.trans
      ((congrArg (fun z : Fin a → V => closure (Set.range z)) he).trans (hf K w)))
    subst K
    have hvw : v = w := Subtype.ext (funext (fun i => Subtype.ext (congrFun he i)))
    cases hvw
    rfl
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hp.pos a) a)
  calc
    Nat.card I * (p ^ a) ^ a = ∑ _ : I, (p ^ a) ^ a := by
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ H : I, 2 * Nat.card (T H) :=
      sum_le_sum fun H _ => card_generating_tuples_ge_half hp hodd H.property
    _ = 2 * Nat.card ((H : I) × T H) := by rw [← mul_sum, Nat.card_sigma]
    _ ≤ 2 * Nat.card (Fin a → V) := Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f hinj)
    _ = _ := by rw [Nat.card_fun, Nat.card_fin, hV, mul_pow, mul_comm ((p ^ a) ^ a), mul_assoc]

end Erdos1160
