module

public import Erdos1160.RadicalFreeSocle
public import Mathlib.SetTheory.Cardinal.Finite
import all Erdos1160.Order2160Sylow
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Centralizers of normal subgroups and order-three normalizers at order 2160 -/

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem order2160_five_dvd_normal (hG : Nat.card G = 2160)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥)
    (N : Subgroup G) [N.Normal] (hn : N ≠ ⊥) : 5 ∣ Nat.card N := by
  by_contra h5
  exact hn (hrad N inferInstance (isSolvable_of_card_dvd_432
    (dvd_432_of_dvd_2160 (hG ▸ N.card_subgroup_dvd_card) h5)))

private theorem order2160_centralizer_normal_eq_bot (hG : Nat.card G = 2160)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥)
    (N : Subgroup G) [N.Normal] (hn : N ≠ ⊥) : centralizer (N : Set G) = ⊥ := by
  let C := centralizer (N : Set G)
  let f := (QuotientGroup.mk' N).comp C.subtype
  have hcenter := center_eq_bot_of_normal_of_radical_free hrad N
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro x hx
    have hπ : QuotientGroup.mk' N (x : G) = 1 := MonoidHom.mem_ker.mp hx
    have hxN : (x : G) ∈ N := (QuotientGroup.eq_one_iff (x : G)).mp hπ
    let y : N := ⟨x, hxN⟩
    have hy : y ∈ center N := by
      rw [Subgroup.mem_center_iff]
      intro z
      apply Subtype.ext
      exact Subgroup.mem_centralizer_iff.mp x.property (z : G) z.property
    have hy1 : y = 1 := Subgroup.mem_bot.mp (hcenter ▸ hy)
    exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (fun z : N => (z : G)) hy1))
  by_contra hc
  have h₁ := order2160_five_dvd_normal hG hrad N hn
  have h₂ := (order2160_five_dvd_normal hG hrad C hc).trans (Subgroup.card_dvd_of_injective f hf)
  have h := Nat.mul_dvd_mul h₁ h₂
  rw [← N.index_eq_card, N.card_mul_index, hG] at h
  exact (by decide : ¬ 25 ∣ 2160) h

/-- The normalizer of every subgroup of order three has trivial core. -/
theorem order2160_normalizer_three_core (hG : Nat.card G = 2160)
    (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥)
    (D : Subgroup G) (hd : Nat.card D = 3) : (normalizer (D : Set G)).normalCore = ⊥ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic D := isCyclic_of_prime_card hd
  have hAut : Nat.card (MulAut D) = 2 := by rw [IsCyclic.card_mulAut, hd]; decide
  let : IsCyclic (MulAut D) := isCyclic_of_prime_card hAut
  let : CommGroup (MulAut D) :=
    { (inferInstance : Group (MulAut D)) with mul_comm := IsMulCommutative.is_comm.comm }
  let H := normalizer (D : Set G)
  let K := H.normalCore
  let f := D.normalizerMonoidHom.comp (Subgroup.inclusion H.normalCore_le)
  let M := (commutator K).map K.subtype
  have hcent : M ≤ centralizer (D : Set G) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyker := Abelianization.commutator_subset_ker f hy
    have ht : (Subgroup.inclusion H.normalCore_le y) ∈ D.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hyker)
    rw [Subgroup.normalizerMonoidHom_ker] at ht
    exact ht
  have hM : M = ⊥ := by
    by_contra hn
    have h := Subgroup.le_centralizer_iff.mp hcent
    rw [order2160_centralizer_normal_eq_bot hG hrad M hn] at h
    have hb := (Subgroup.eq_bot_iff_card D).mp (le_bot_iff.mp h)
    omega
  have hb := (Subgroup.map_eq_bot_iff_of_injective (commutator K) K.subtype_injective).mp hM
  let : IsMulCommutative K := (commutator_eq_bot_iff K).mp hb
  let : CommGroup K := { (inferInstance : Group K) with mul_comm := IsMulCommutative.is_comm.comm }
  exact hrad K inferInstance inferInstance

end Erdos1160
