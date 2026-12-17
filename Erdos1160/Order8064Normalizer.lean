module

public import Erdos1160.RepeatedPrimeCycleNormalizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order8064

abbrev Ambient := Perm (Fin 21)

theorem normalizer_bounds (s : Ambient) (hs : orderOf s = 7)
    (htype : s.cycleType = Multiset.replicate 3 7) :
    let N := normalizer (zpowers s : Set Ambient)
    Nat.card N ∣ 12348 ∧ Nat.card (Perm.sign.comp N.subtype).ker * 2 ∣ 12348 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let C := zpowers s
  let N := normalizer (C : Set Ambient)
  let f := Perm.sign.comp N.subtype
  have hC : Nat.card C = 7 := (Nat.card_zpowers s).trans hs
  have hcent : Nat.card (centralizer ({s} : Set Ambient)) = 2058 := by
    rw [Perm.nat_card_centralizer, htype]
    decide +kernel
  let g := C.normalizerMonoidHom
  have hker : Nat.card g.ker = 2058 := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Ambient)))).toEquiv]
    change Nat.card (centralizer ((zpowers s : Subgroup (Ambient)) : Set (Ambient))) = _
    rw [zpowers_eq_closure, centralizer_closure, hcent]
  have haut : Nat.card (MulAut C) = 6 := by
    let : IsCyclic C := isCyclic_of_prime_card hC
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime (by decide : Nat.Prime 7)]
  have hN : Nat.card N ∣ 12348 := by
    rw [← Subgroup.card_ker_mul_card_range g, hker]
    exact Nat.mul_dvd_mul_left 2058 (haut ▸ g.range.card_subgroup_dvd_card)
  have hnot : ¬ centralizer ({s} : Set (Ambient)) ≤ alternatingGroup (Fin 21) := by
    intro h
    have hh := (Perm.centralizer_le_alternating_iff.mp h).2.2 7
    rw [htype, Multiset.count_replicate_self] at hh
    omega
  obtain ⟨x, hx, hh⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hcen : x ∈ centralizer (C : Set (Ambient)) := by
    change x ∈ centralizer ((zpowers s : Subgroup (Ambient)) : Set (Ambient))
    rwa [zpowers_eq_closure, centralizer_closure]
  let y : N := ⟨x, centralizer_le_normalizer _ hcen⟩
  have hsy : f y ≠ 1 := fun h => hh (Perm.mem_alternatingGroup.mpr h)
  have htwo : 2 ≤ Nat.card f.range := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨f y, ⟨y, rfl⟩⟩, 1, fun h => hsy (congrArg Subtype.val h)⟩⟩
  have hle : Nat.card f.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using f.range.card_le_card_group
  refine ⟨hN, ?_⟩
  change Nat.card f.ker * 2 ∣ _
  rw [← show Nat.card f.range = 2 by omega, Subgroup.card_ker_mul_card_range f]
  exact hN

end Erdos1160.Order8064
