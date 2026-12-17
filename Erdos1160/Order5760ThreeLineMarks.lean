module

public import Erdos1160.PrimePowerSubgroupMarks
public import Mathlib.GroupTheory.Perm.Centralizer

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160

theorem order5760_three_normalizer_marks (s : Perm (Fin 16))
    (hs : s.cycleType = Multiset.replicate 5 3) :
    let A := normalizer (zpowers s : Set (Perm (Fin 16)))
    Nat.card A ≤ 58320 ∧ Nat.card {U : Subgroup A // Nat.card U = 8} ≤ 58320 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Z := zpowers s
  let A := normalizer (Z : Set (Perm (Fin 16)))
  let f := Z.normalizerMonoidHom
  have hZ : Nat.card Z = 3 := by rw [Nat.card_zpowers, ← s.lcm_cycleType, hs]; decide
  have hcent : Nat.card (centralizer ({s} : Set (Perm (Fin 16)))) = 29160 := by
    rw [Perm.nat_card_centralizer, Fintype.card_fin, hs]
    decide +kernel
  have hk : Nat.card f.ker = 29160 := by
    change Nat.card Z.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (subgroupOfEquivOfLe (centralizer_le_normalizer (Z : Set (Perm (Fin 16))))).toEquiv]
    change Nat.card (centralizer ((zpowers s : Subgroup (Perm (Fin 16))) : Set (Perm (Fin 16)))) = 29160
    rwa [zpowers_eq_closure, centralizer_closure]
  let : IsCyclic Z := isCyclic_of_prime_card hZ
  have ha : Nat.card (MulAut Z) = 2 := by rw [IsCyclic.card_mulAut, hZ]; decide
  have hr : Nat.card f.range ∣ 2 := ha ▸ f.range.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card A at hprod
  rw [hk] at hprod
  have hA : Nat.card A = 29160 ∨ Nat.card A = 58320 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hr with h | h <;> rw [h] at hprod <;> omega
  have hU (U : Sylow 2 A) : (Nat.card U = 8 ∨ Nat.card U = 16) ∧ U.index = 3645 := by
    rcases hA with h | h
    · obtain ⟨hc, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul U (a := 3) (k := 3645) h (by decide)
      exact ⟨Or.inl hc, hi⟩
    · obtain ⟨hc, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul U (a := 4) (k := 3645) h (by decide)
      exact ⟨Or.inr hc, hi⟩
  let V : Sylow 2 A := default
  have hsyl : Nat.card (Sylow 2 A) ≤ 3645 := Nat.le_of_dvd (by decide) ((hU V).2 ▸ V.card_dvd_index)
  have h8 (T : Type) [Group T] [Finite T] (h : Nat.card T = 2 ^ 3) :
      Nat.card {U : Subgroup T // Nat.card U = 8} ≤ 1 := card_subgroups_full_order_le_one T h
  have h16 := card_subgroups_prime_power_step_le (a := 3) (b := 3) Nat.prime_two (by decide) (by decide +kernel) h8
  let B (U : Sylow 2 A) := {T : Subgroup U // Nat.card T = 8}
  let I := {T : Subgroup A // Nat.card T = 8}
  let g (v : (U : Sylow 2 A) × B U) : I :=
    ⟨v.2.val.map v.1.toSubgroup.subtype, (card_map_of_injective v.1.toSubgroup.subtype_injective).trans v.2.property⟩
  have hg : Function.Surjective g := by
    intro T
    have hp : IsPGroup 2 T.val := IsPGroup.of_card (n := 3) T.property
    obtain ⟨U, hTU⟩ := hp.exists_le_sylow
    exact ⟨⟨U, T.val.subgroupOf U.toSubgroup,
      (Nat.card_congr (subgroupOfEquivOfLe hTU).toEquiv).trans T.property⟩,
      Subtype.ext (map_subgroupOf_eq_of_le hTU)⟩
  have hb (U : Sylow 2 A) : Nat.card (B U) ≤ 16 := by
    rcases (hU U).1 with h | h
    · exact (h8 U h).trans (by decide)
    · exact h16 U h
  let : Fintype (Sylow 2 A) := Fintype.ofFinite _
  refine ⟨show Nat.card A ≤ 58320 by omega, ?_⟩
  calc
    Nat.card I ≤ Nat.card ((U : Sylow 2 A) × B U) := Nat.card_le_card_of_surjective g hg
    _ = ∑ U : Sylow 2 A, Nat.card (B U) := Nat.card_sigma
    _ ≤ ∑ _ : Sylow 2 A, 16 := sum_le_sum fun U _ => hb U
    _ = Nat.card (Sylow 2 A) * 16 := by simp [Nat.card_eq_fintype_card]
    _ ≤ 58320 := Nat.mul_le_mul_right 16 hsyl

end Erdos1160
