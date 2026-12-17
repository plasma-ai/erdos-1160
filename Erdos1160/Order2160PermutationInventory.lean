module

public import Erdos1160.SylowSubgroupInventory
public import Mathlib.SetTheory.Cardinal.Finite
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SylowCore
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Erdos1160.SplitActionCount
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.IndexNormal

/-! # Binary and ternary subgroup counts in the symmetric group on ten points -/

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160

private theorem order2160_subgroups_in_sylows {X : Type*} [Group X] [Finite X]
    {p a B : ℕ} [Fact p.Prime]
    (hB : ∀ S : Sylow p X, Nat.card {U : Subgroup S // Nat.card U = p ^ a} ≤ B) :
    Nat.card {U : Subgroup X // Nat.card U = p ^ a} ≤ Nat.card (Sylow p X) * B := by
  classical
  let : Fintype (Sylow p X) := Fintype.ofFinite _
  let C := Σ S : Sylow p X, {U : Subgroup S // Nat.card U = p ^ a}
  let decode (z : C) : {U : Subgroup X // Nat.card U = p ^ a} :=
    ⟨z.2.val.map z.1.toSubgroup.subtype,
      (Subgroup.card_map_of_injective z.1.toSubgroup.subtype_injective).trans z.2.property⟩
  have hsur : Function.Surjective decode := by
    rintro ⟨U, hU⟩
    obtain ⟨S, hs⟩ := (IsPGroup.of_card (p := p) hU).exists_le_sylow
    let T := U.subgroupOf (S : Subgroup X)
    have ht : Nat.card T = p ^ a := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hs).toEquiv).trans hU
    exact ⟨⟨S, T, ht⟩, Subtype.ext (Subgroup.map_subgroupOf_eq_of_le hs)⟩
  calc
    _ ≤ Nat.card C := Nat.card_le_card_of_surjective decode hsur
    _ = ∑ S : Sylow p X, Nat.card {U : Subgroup S // Nat.card U = p ^ a} := Nat.card_sigma
    _ ≤ ∑ _S : Sylow p X, B := Finset.sum_le_sum fun S _ => hB S
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem order2160_subgroups_sixteen {X : Type*} [Group X] [Finite X] (hX : Nat.card X = 256) :
    Nat.card {U : Subgroup X // Nat.card U = 16} ≤ Nat.choose 256 4 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let C := {s : Finset X // s.card = 4}
  have hcover (U : {U : Subgroup X // Nat.card U = 16}) :
      ∃ s : C, Subgroup.closure ((s.val : Finset X) : Set X) = U.val := by
    let : Fintype U.val := Fintype.ofFinite _
    have hRank : Group.rank U.val ≤ 4 := rank_le_of_card_prime_pow U.val Nat.prime_two U.property
    obtain ⟨A, ha, hgen⟩ := Group.rank_spec U.val
    have hsize : 4 ≤ (Finset.univ : Finset U.val).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, U.property]
      decide
    obtain ⟨T, hAT, _, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) (ha.le.trans hRank) hsize
    have hTgen : Subgroup.closure (T : Set U.val) = ⊤ :=
      top_unique (hgen ▸ Subgroup.closure_mono (show (A : Set U.val) ⊆ T from hAT))
    let s := T.map (Function.Embedding.subtype (fun x : X => x ∈ U.val))
    refine ⟨⟨s, (Finset.card_map _).trans hT⟩, ?_⟩
    change Subgroup.closure ((T.map _ : Finset X) : Set X) = U.val
    rw [Finset.coe_map]
    change Subgroup.closure (U.val.subtype '' (T : Set U.val)) = U.val
    rw [← MonoidHom.map_closure, hTgen, Subgroup.map_top, Subgroup.range_subtype]
  choose code hcode using hcover
  have hi : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    rw [← hcode a, ← hcode b, hab]
  calc
    _ ≤ Nat.card C := Nat.card_le_card_of_injective code hi
    _ = Nat.choose 256 4 := by
      change Nat.card {s : Finset X // s.card = 4} = _
      rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, ← Nat.card_eq_fintype_card, hX]

private theorem order2160_subgroups_twenty_seven {X : Type*} [Group X] [Finite X] (hX : Nat.card X = 81) :
    Nat.card {U : Subgroup X // Nat.card U = 27} ≤ 81 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Z := Multiplicative (ZMod 3)
  have hZ : Nat.card Z = 3 := by change Nat.card (ZMod 3) = 3; exact Nat.card_zmod _
  have hcover (U : {U : Subgroup X // Nat.card U = 27}) : ∃ f : X →* Z, f.ker = U.val := by
    have h := U.val.card_mul_index
    rw [U.property, hX] at h
    have hidx : U.val.index = 3 := by omega
    let : U.val.Normal := Subgroup.normal_of_index_eq_minFac_card
      (hidx.trans (by rw [hX]; decide +kernel))
    have hq : Nat.card (X ⧸ U.val) = 3 := U.val.index_eq_card.symm.trans hidx
    let : IsCyclic (X ⧸ U.val) := isCyclic_of_prime_card hq
    let e : (X ⧸ U.val) ≃* Z := mulEquivOfCyclicCardEq (hq.trans hZ.symm)
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' U.val), ?_⟩
    ext x
    change e (QuotientGroup.mk' U.val x) = 1 ↔ x ∈ U.val
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff x
  choose code hcode using hcover
  have hi : Function.Injective code := fun a b he =>
    Subtype.ext ((hcode a).symm.trans ((congrArg MonoidHom.ker he).trans (hcode b)))
  have hr : Group.rank X ≤ 4 := rank_le_of_card_prime_pow X Nat.prime_three hX
  let : Finite (X →* Z) := Finite.of_injective (fun f : X →* Z => (f : X → Z)) DFunLike.coe_injective
  calc
    _ ≤ Nat.card (X →* Z) := Nat.card_le_card_of_injective _ hi
    _ ≤ Nat.card Z ^ Group.rank X := card_monoidHom_le_card_pow_rank
    _ ≤ 3 ^ 4 := by rw [hZ]; exact Nat.pow_le_pow_right (by decide) hr
    _ = 81 := by decide

theorem order2160_degree_ten_inventory :
    Nat.card {U : Subgroup (Perm (Fin 10)) // Nat.card U = 16} ≤ 2477685672000 ∧
    Nat.card {U : Subgroup (Perm (Fin 10)) // Nat.card U = 27} ≤ 3628800 := by
  let X := Perm (Fin 10)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hX : Nat.card X = 3628800 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have h₂ (S : Sylow 2 X) : Nat.card S = 256 ∧ S.index = 14175 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 8) (k := 14175) hX (by decide)
  have h₃ (S : Sylow 3 X) : Nat.card S = 81 ∧ S.index = 44800 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 4) (k := 44800) hX (by decide)
  let S : Sylow 2 X := default
  let T : Sylow 3 X := default
  have hs : Nat.card (Sylow 2 X) ≤ 14175 := Nat.le_of_dvd (by decide) ((h₂ S).2 ▸ S.card_dvd_index)
  have ht : Nat.card (Sylow 3 X) ≤ 44800 := Nat.le_of_dvd (by decide) ((h₃ T).2 ▸ T.card_dvd_index)
  constructor
  · exact (order2160_subgroups_in_sylows (p := 2) (a := 4)
      (fun U : Sylow 2 X => order2160_subgroups_sixteen (h₂ U).1)).trans
      ((Nat.mul_le_mul_right _ hs).trans_eq (by decide +kernel))
  · exact (order2160_subgroups_in_sylows (p := 3) (a := 3)
      (fun U : Sylow 3 X => order2160_subgroups_twenty_seven (h₃ U).1)).trans
      ((Nat.mul_le_mul_right _ ht).trans_eq (by decide +kernel))

end Erdos1160
