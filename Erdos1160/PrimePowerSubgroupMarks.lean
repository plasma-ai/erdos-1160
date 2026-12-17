module

public import Erdos1160.IndexPrimeSubgroupMark
import Mathlib.GroupTheory.Sylow

@[expose] public section

open Subgroup Finset

namespace Erdos1160

/-- Count subgroups one layer below the ambient group, then restrict the remaining marks to each layer. -/
theorem card_subgroups_prime_power_step_le {p a b M : ℕ} (hp : p.Prime) (hba : b ≤ a)
    (hmin : (p ^ (a + 1)).minFac = p)
    (hb : ∀ (T : Type) [Group T] [Finite T], Nat.card T = p ^ a →
      Nat.card {U : Subgroup T // Nat.card U = p ^ b} ≤ M)
    (V : Type) [Group V] [Finite V] (hV : Nat.card V = p ^ (a + 1)) :
    Nat.card {U : Subgroup V // Nat.card U = p ^ b} ≤ (p ^ (a + 1) / (p - 1)) * M := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let I := {H : Subgroup V // H.index = p}
  let : Fintype I := Fintype.ofFinite I
  let J (i : I) := {U : Subgroup i.val // Nat.card U = p ^ b}
  let X := {U : Subgroup V // Nat.card U = p ^ b}
  let f (t : (i : I) × J i) : X :=
    ⟨t.2.val.map t.1.val.subtype, (card_map_of_injective t.1.val.subtype_injective).trans t.2.property⟩
  have hf : Function.Surjective f := by
    intro U
    obtain ⟨H, hH, hUH⟩ := Sylow.exists_subgroup_card_pow_prime_le p
      (show p ^ a ∣ Nat.card V by rw [hV, pow_succ]; exact dvd_mul_right _ _) U.val U.property hba
    have hi : H.index = p := by rw [Subgroup.index_eq_card_div, hH, hV, pow_succ', Nat.mul_div_cancel _ (pow_pos hp.pos a)]
    let i : I := ⟨H, hi⟩
    let j : J i := ⟨U.val.subgroupOf H, (Nat.card_congr (subgroupOfEquivOfLe hUH).toEquiv).trans U.property⟩
    exact ⟨⟨i, j⟩, Subtype.ext (map_subgroupOf_eq_of_le hUH)⟩
  have hi (i : I) : Nat.card i.val = p ^ a := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    have he := i.val.card_mul_index
    rw [i.property, hV, pow_succ] at he
    exact he
  calc
    Nat.card X ≤ Nat.card ((i : I) × J i) := Nat.card_le_card_of_surjective f hf
    _ = ∑ i : I, Nat.card (J i) := Nat.card_sigma
    _ ≤ ∑ _i : I, M := sum_le_sum (fun i _ => hb i.val (hi i))
    _ = Nat.card I * M := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right M (card_index_prime_subgroups_le hp hV hmin)

theorem card_subgroups_full_order_le_one (V : Type) [Group V] [Finite V] {u : ℕ}
    (hV : Nat.card V = u) : Nat.card {U : Subgroup V // Nat.card U = u} ≤ 1 := by
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun a b => Subtype.ext ?_⟩
  have he (T : {U : Subgroup V // Nat.card U = u}) : T.val = ⊤ :=
    eq_of_le_of_card_ge le_top ((card_top.trans hV).trans T.property.symm).le
  exact (he a).trans (he b).symm

end Erdos1160
