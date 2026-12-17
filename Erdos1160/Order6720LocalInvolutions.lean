module

public import Erdos1160.Order6720ClassIncidence
import all Erdos1160.Order6720ClassIncidence
import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

open Subgroup

namespace Erdos1160.Order6720

/-- The centralizer of a Sylow seven subgroup has three involutions. -/
theorem three_local_involutions {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 6720) (P : Sylow 7 G)
    (hc : Nat.card (centralizer (P : Set G)) = 28)
    (hfour : ∀ x : G, orderOf x = 4 → ¬ 7 ∣ Nat.card (centralizer ({x} : Set G))) :
    Nat.card {x : G // orderOf x = 2 ∧ x ∈ centralizer (P : Set G)} = 3 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let C := centralizer (P : Set G)
  let S : Sylow 2 C := default
  have hP : Nat.card P = 7 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hPC : P.toSubgroup ≤ C := le_centralizer_iff_isMulCommutative.mpr (inferInstance : IsCyclic P).isMulCommutative
  let K := P.toSubgroup.subgroupOf C
  have hK : Nat.card K = 7 := (Nat.card_congr (subgroupOfEquivOfLe hPC).toEquiv).trans hP
  have hcent : K ≤ center C := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext ((mem_centralizer_iff.mp y.property x.val hx).symm)
  have hS : Nat.card S = 4 := by rw [S.card_eq_multiplicity, show Nat.card C = 28 from hc]; decide +kernel
  let N := normalizer (S : Set C)
  have hd7 : 7 ∣ Nat.card N := hK ▸ card_dvd_of_le (hcent.trans (center_le_normalizer _))
  have hd4 : 4 ∣ Nat.card N := hS ▸ card_dvd_of_le S.toSubgroup.le_normalizer
  have hd28 : 28 ∣ Nat.card N := (show Nat.Coprime 4 7 by decide).mul_dvd_of_dvd_of_dvd hd4 hd7
  have hN : Nat.card N = 28 := Nat.dvd_antisymm (hc ▸ N.card_subgroup_dvd_card) hd28
  have hidx := N.card_mul_index
  change Nat.card N * (normalizer (S : Set C)).index = Nat.card C at hidx
  rw [hN, hc, ← S.card_eq_index_normalizer] at hidx
  let : Subsingleton (Sylow 2 C) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hmem (x : C) (hx : orderOf x = 2) : x ∈ S := by
    have hp : IsPGroup 2 (zpowers x) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
    obtain ⟨T, hT⟩ := hp.exists_le_sylow
    exact Subsingleton.elim T S ▸ hT (mem_zpowers x)
  let A : Set S := Set.univ \ {1}
  have he : A ≃ {x : G // orderOf x = 2 ∧ x ∈ C} := by
    refine { toFun := fun x => ⟨((x.val : C) : G), ?_, (x.val : C).property⟩
             invFun := fun x => ⟨⟨⟨x.val, x.property.2⟩, ?_⟩, ?_⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }
    · have hn : orderOf (x.val : S) ≠ 1 := fun h => x.property.2 (orderOf_eq_one_iff.mp h)
      have hd := orderOf_dvd_natCard (x.val : S)
      rw [hS] at hd
      have h4 : orderOf (x.val : S) ≠ 4 := by
        intro h
        have hh := hfour ((x.val : C) : G) (((orderOf_coe (x.val : C)).trans (orderOf_coe x.val)).trans h)
        exact hh (hP ▸ card_dvd_of_le ((centralizes_sylow_iff _ P).mp (x.val : C).property))
      rw [orderOf_coe, orderOf_coe]
      have ha := Nat.mem_divisors.mpr ⟨hd, (by decide : 4 ≠ 0)⟩
      have tt : ∀ n ∈ (4 : ℕ).divisors, n ≠ 1 → n ≠ 4 → n = 2 := by decide
      exact tt _ ha hn h4
    · exact hmem _ ((orderOf_coe (⟨x.val, x.property.2⟩ : C)).symm.trans x.property.1)
    · refine ⟨Set.mem_univ _, ?_⟩
      intro h
      have heq : x.val = 1 := congrArg (fun s : S => ((s : C) : G)) h
      have ht := x.property.1
      rw [heq, orderOf_one] at ht
      omega
  rw [← Nat.card_congr he, Nat.card_coe_set_eq]
  change (Set.univ \ ({1} : Set S)).ncard = 3
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, hS]

end Erdos1160.Order6720
