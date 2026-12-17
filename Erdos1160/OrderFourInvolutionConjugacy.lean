module

public import Erdos1160.OrderFourAutomorphismInvolutions
public import Mathlib.GroupTheory.Sylow

/-!
# Conjugacy of nonidentity involutions in order-four automorphism groups
-/

@[expose] public section

open scoped Pointwise

namespace Erdos1160

private theorem exists_sylow_two_eq_zpowers_of_orderOf_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ∣ 6) (x : G) (hx : orderOf x = 2) :
    ∃ S : Sylow 2 G, S.toSubgroup = Subgroup.zpowers x := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := Subgroup.zpowers x
  have hH : Nat.card H = 2 := (Nat.card_zpowers x).trans hx
  have hindex : ¬ 2 ∣ H.index := by
    intro hd
    have hcard := H.card_mul_index
    rw [hH] at hcard
    have hfour : 4 ∣ Nat.card G := hcard ▸ Nat.mul_dvd_mul_left 2 hd
    exact (by decide : ¬ 4 ∣ 6) (hfour.trans hG)
  exact ⟨(IsPGroup.of_card (n := 1) (by simpa only [pow_one] using hH)).toSylow hindex, rfl⟩

/-- Any two nonidentity involutions of the automorphism group of a group of order four
are conjugate. Their order-two cyclic subgroups are Sylow subgroups. -/
theorem isConj_nonidentity_involutive_mulAut_order_four {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 4) {α β : MulAut N} (hα : α ≠ 1) (hβ : β ≠ 1)
    (hα₂ : α ^ 2 = 1) (hβ₂ : β ^ 2 = 1) : IsConj α β := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  have hcard := card_mulAut_order_four_dvd_six hN
  have hαord : orderOf α = 2 := orderOf_eq_prime hα₂ hα
  have hβord : orderOf β = 2 := orderOf_eq_prime hβ₂ hβ
  obtain ⟨S, hS⟩ := exists_sylow_two_eq_zpowers_of_orderOf_two hcard α hαord
  obtain ⟨T, hT⟩ := exists_sylow_two_eq_zpowers_of_orderOf_two hcard β hβord
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (MulAut N) S T
  have hmap := congrArg (fun P : Sylow 2 (MulAut N) => P.toSubgroup) hu
  rw [Sylow.coe_subgroup_smul, hS, hT] at hmap
  have hmem : MulAut.conj u α ∈ Subgroup.zpowers β := hmap ▸
    Subgroup.mem_map_of_mem (MulAut.conj u).toMonoidHom (Subgroup.mem_zpowers α)
  have hfinite := isOfFinOrder_of_finite β
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hfinite.mem_zpowers_iff_mem_range_orderOf.mp hmem)
  have hk₂ : k < 2 := hβord ▸ Finset.mem_range.mp hk
  interval_cases k
  · rw [pow_zero] at he
    exact (hα ((MulAut.conj u).injective (he.symm.trans (MulAut.conj u).map_one.symm))).elim
  · rw [pow_one] at he
    exact isConj_iff.mpr ⟨u, he.symm⟩

end Erdos1160

/-- info: 'Erdos1160.isConj_nonidentity_involutive_mulAut_order_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isConj_nonidentity_involutive_mulAut_order_four
