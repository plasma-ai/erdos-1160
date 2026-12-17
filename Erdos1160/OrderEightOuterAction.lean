module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.OrderFourAutomorphismInvolutions
import Erdos1160.OrderEightRank

/-!
# Outer actions on a nonabelian group of order eight

The kernel of the action on the order-four Frattini quotient consists
exactly of the inner automorphisms.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A nonabelian group of order eight has generator rank two. -/
theorem rank_eq_two_of_nonabelian_order_eight {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) : Group.rank N = 2 := by
  have hle : Group.rank N ≤ 2 := by
    rcases rank_le_two_or_mulEquiv_elementary_eight N hN with h | h
    · exact h
    · obtain ⟨e⟩ := h
      exact (hnc ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩).elim
  have hr₀ : Group.rank N ≠ 0 := fun h => by
    let : Subsingleton N := Group.rank_eq_zero_iff.mp h
    exact hnc ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  have hr₁ : Group.rank N ≠ 1 := fun h => by
    obtain ⟨s, hs, hgen⟩ := Group.rank_spec N
    rw [h] at hs
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    let : IsCyclic N := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨x, by simpa only [Subgroup.zpowers_eq_closure, Finset.coe_singleton] using hgen⟩
    let : CommGroup N := IsCyclic.commGroup
    exact hnc ⟨⟨mul_comm⟩⟩
  omega

/-- The center of a nonabelian group of order eight has at most two elements. -/
theorem card_center_nonabelian_order_eight_le {N : Type*} [Group N] [Finite N]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) : Nat.card (center N) ≤ 2 := by
  let Z := center N
  by_contra! hlarge
  have hmul := Z.card_mul_index
  rw [hN] at hmul
  have hidx : Z.index ≤ 2 := by
    by_contra! h
    have hp := Nat.mul_le_mul (show 3 ≤ Nat.card Z from hlarge) (show 3 ≤ Z.index from h)
    omega
  have hQ : Nat.card (N ⧸ Z) ∣ 2 := by
    have he : Nat.card (N ⧸ Z) = 1 ∨ Nat.card (N ⧸ Z) = 2 := by
      rw [← Z.index_eq_card]
      have hi : 0 < Z.index := Z.index_eq_card ▸ Nat.card_pos
      omega
    rcases he with h | h <;> simp [h]
  let : IsCyclic (N ⧸ Z) := isCyclic_of_card_dvd_prime (p := 2) hQ
  exact hnc (isMulCommutative_of_isCyclic_quotient_center_self N)

private theorem ker_order_eight_conj_eq_center {N : Type*} [Group N] :
    (MulAut.conj : N →* MulAut N).ker = center N := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro hx y
    have hy := DFunLike.congr_fun hx y
    change x * y * x⁻¹ = y at hy
    exact (mul_inv_eq_iff_eq_mul.mp hy).symm
  · intro hx
    apply MulEquiv.ext
    intro y
    change x * y * x⁻¹ = y
    rw [← hx y, mul_inv_cancel_right]

/-- Every automorphism trivial on the Frattini quotient of a nonabelian group
of order eight is conjugation by an element of the group. -/
theorem ker_frattiniQuotientMulAut_eq_conj_range_of_nonabelian_order_eight {N : Type*}
    [Group N] [Finite N] (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) :
    (frattiniQuotientMulAut N).ker = (MulAut.conj : N →* MulAut N).range := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun α : MulAut N => (α : N → N)) DFunLike.coe_injective
  let f := frattiniQuotientMulAut N
  let c : N →* MulAut N := MulAut.conj
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 3) hN
  have hr := rank_eq_two_of_nonabelian_order_eight hN hnc
  have hQ := card_frattini_quotient_two_pow_rank hp
  rw [hr] at hQ
  have hF : Nat.card (frattini N) = 2 := by
    have hmul := (frattini N).card_mul_index
    rw [index_eq_card, hQ, hN] at hmul
    omega
  have hker : Nat.card f.ker ≤ 4 := by
    have hd := card_ker_frattiniQuotientMulAut_dvd N
    rw [hF, hr] at hd
    exact Nat.le_of_dvd (by decide) hd
  have hcentre : Nat.card c.ker ≤ 2 := by
    rw [ker_order_eight_conj_eq_center]
    exact card_center_nonabelian_order_eight_le hN hnc
  have hinner : 4 ≤ Nat.card c.range := by
    have hmul := card_ker_mul_card_range c
    rw [hN] at hmul
    by_contra! h
    have hle := Nat.mul_le_mul hcentre (show Nat.card c.range ≤ 3 from by omega)
    omega
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  have hcomm (a b : N ⧸ frattini N) : a * b = b * a :=
    e.injective (by rw [map_mul, map_mul, mul_comm])
  have hsub : c.range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini N) q
    let π := QuotientGroup.mk' (frattini N)
    change π (x * y * x⁻¹) = π y
    rw [map_mul, map_mul, map_inv, hcomm (π x) (π y), mul_inv_cancel_right]
  exact (eq_of_le_of_card_ge hsub (hker.trans hinner)).symm

/-- A 2-group acting on the Frattini quotient of a nonabelian group of order eight
has image of order at most two. -/
theorem card_two_group_action_on_order_eight_frattini_quotient_le {N Q : Type*}
    [Group N] [Finite N] [Group Q] [Finite Q]
    (hN : Nat.card N = 8) (hnc : ¬ IsMulCommutative N) (hpQ : IsPGroup 2 Q)
    (φ : Q →* MulAut (N ⧸ frattini N)) : Nat.card φ.range ≤ 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut (N ⧸ frattini N)) := Finite.of_injective
    (fun α : MulAut (N ⧸ frattini N) => (α : (N ⧸ frattini N) → (N ⧸ frattini N)))
    DFunLike.coe_injective
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 3) hN
  have hQ : Nat.card (N ⧸ frattini N) = 4 := by
    rw [card_frattini_quotient_two_pow_rank hp, rank_eq_two_of_nonabelian_order_eight hN hnc]
    rfl
  obtain ⟨k, hk⟩ := (hpQ.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective).exists_card_eq
  have hd := φ.range.card_subgroup_dvd_card.trans (card_mulAut_order_four_dvd_six hQ)
  have hsmall : k ≤ 1 := by
    by_contra! h
    have hfour : 4 ∣ Nat.card φ.range := hk ▸ pow_dvd_pow 2 (show 2 ≤ k from h)
    exact (by decide : ¬ 4 ∣ 6) (hfour.trans hd)
  rw [hk]
  exact Nat.pow_le_pow_right (by decide) hsmall

end Erdos1160

/-- info: 'Erdos1160.ker_frattiniQuotientMulAut_eq_conj_range_of_nonabelian_order_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ker_frattiniQuotientMulAut_eq_conj_range_of_nonabelian_order_eight

/-- info: 'Erdos1160.card_two_group_action_on_order_eight_frattini_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_two_group_action_on_order_eight_frattini_quotient_le
