module

public import Erdos1160.PrimePowerSubgroupMarks
public import Erdos1160.SharedSylowDegreeBound
public import Erdos1160.PrimeOrderPermutationInventory

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedThirteen

noncomputable abbrev order6480AmbientSylow (d : ℕ) := (default : Sylow 3 (Perm (Fin d)))
abbrev order6480Marks (d : ℕ) := {T : Subgroup (order6480AmbientSylow d) // Nat.card T = 81}
noncomputable def order6480Mark {d : ℕ} (b : order6480Marks d) : Subgroup (Perm (Fin d)) :=
  b.val.map (order6480AmbientSylow d).toSubgroup.subtype

theorem exists_order6480_mark {G : Type} [Group G] [Finite G] {d : ℕ} (P : Sylow 3 G)
    (hu : Nat.card P = 81) (hf : ∃ f : G →* Perm (Fin d), Function.Injective f) :
    ∃ j : G →* Perm (Fin d), Function.Injective j ∧ ∃ b : order6480Marks d,
      P.toSubgroup.map j = order6480Mark b := by
  classical
  obtain ⟨f, hf⟩ := hf
  obtain ⟨U, hU⟩ := (P.isPGroup'.map f).exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (Perm (Fin d)) U (order6480AmbientSylow d)
  let j := (MulAut.conj a).toMonoidHom.comp f
  have hj : Function.Injective j := (MulAut.conj a).injective.comp hf
  let W := P.toSubgroup.map j
  have hWV : W ≤ (order6480AmbientSylow d).toSubgroup := by
    rw [← ha]
    change P.toSubgroup.map ((MulAut.conj a).toMonoidHom.comp f) ≤ U.toSubgroup.map (MulAut.conj a).toMonoidHom
    rw [← Subgroup.map_map]
    exact Subgroup.map_mono hU
  let T := W.subgroupOf (order6480AmbientSylow d).toSubgroup
  have hT : Nat.card T = 81 := (Nat.card_congr (subgroupOfEquivOfLe hWV).toEquiv).trans
    ((card_map_of_injective hj).trans hu)
  exact ⟨j, hj, ⟨T, hT⟩, (map_subgroupOf_eq_of_le hWV).symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_faithful_action_of_simple_order6480 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6480) :
    ∃ f : G →* Perm (Fin 20), Function.Injective f :=
  exists_faithful_action_of_shared_sylow_bound (p := 3) (a := 4) (m := 80) (u := 81) (v := 27)
    (by decide +kernel) hG (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem order6480_mark_bounds :
    Nat.card (order6480Marks 16) ≤ 364 * 121 ∧
      Nat.card (order6480Marks 20) ≤ 3280 * 1093 * 364 * 121 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h4 (T : Type) [Group T] [Finite T] (hT : Nat.card T = 3 ^ 4) :
      Nat.card {U : Subgroup T // Nat.card U = 3 ^ 4} ≤ 1 := card_subgroups_full_order_le_one T hT
  have h5 := card_subgroups_prime_power_step_le (a := 4) Nat.prime_three (by decide : 4 ≤ 4) (by decide +kernel) h4
  have h6 := card_subgroups_prime_power_step_le (a := 5) Nat.prime_three (by decide : 4 ≤ 5) (by decide +kernel) h5
  have h7 := card_subgroups_prime_power_step_le (a := 6) Nat.prime_three (by decide : 4 ≤ 6) (by decide +kernel) h6
  have h8 := card_subgroups_prime_power_step_le (a := 7) Nat.prime_three (by decide : 4 ≤ 7) (by decide +kernel) h7
  have h16 : Nat.card (Perm (Fin 16)) = 3 ^ 6 * 28700672000 := by rw [Nat.card_perm, Nat.card_fin]; decide +kernel
  have h20 : Nat.card (Perm (Fin 20)) = 3 ^ 8 * 370812682240000 := by rw [Nat.card_perm, Nat.card_fin]; decide +kernel
  exact ⟨h6 _ (sylow_card_index_of_card_eq_prime_pow_mul (order6480AmbientSylow 16) h16 (by decide +kernel)).1,
    (h8 _ (sylow_card_index_of_card_eq_prime_pow_mul (order6480AmbientSylow 20) h20 (by decide +kernel)).1).trans_eq (by decide +kernel)⟩

end Erdos1160.SeedThirteen
