module

public import Erdos1160.PointwiseElementaryCenterObstruction

import Erdos1160.ElementaryFrattiniCardFour
import Erdos1160.OrderFourAndSix

/-!
# Central quotients of order-32 Frattini kernels

The Frattini image in the quotient by the embedded center is elementary
of order four, so it is central in the quotient.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

/-- Conjugation acts trivially on the central quotient of a noncommutative
Frattini kernel of order 32 and center of order eight. -/
theorem order32_frattini_central_quotient_action_trivial {N E Q : Type}
    [Group N] [Group E] [Finite E] [Group Q]
    (S : GroupExtension N E Q) (hE : IsPGroup 2 E) (hΦ : S.inl.range = frattini E)
    (hN : Nat.card N = 32) (hZ : Nat.card (center N) = 8) (hNnc : ¬ IsMulCommutative N)
    (g : E) (n : N) :
    QuotientGroup.mk' (center N) (S.conjAct g n) = QuotientGroup.mk' (center N) n := by
  let : Finite N := Finite.of_injective S.inl S.inl_injective
  let K := (center N).map S.inl
  let : K.Normal := ⟨fun x hx a => by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [← S.inl_conjAct_comm]
    exact mem_map_of_mem S.inl ((centerCongr (S.conjAct a)) ⟨z, hz⟩).property⟩
  let q := QuotientGroup.mk' K
  let f := q.comp S.inl
  have hfker : f.ker = center N := by
    ext z
    rw [MonoidHom.mem_ker]
    change (S.inl z : E ⧸ K) = 1 ↔ z ∈ center N
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨w, hw, he⟩
      exact (S.inl_injective he) ▸ hw
    · exact mem_map_of_mem S.inl
  have hfrattini : f.range = frattini (E ⧸ K) := by
    change (q.comp S.inl).range = _
    rw [MonoidHom.range_comp, hΦ]
    exact map_frattini_of_surjective_isPGroup_two hE q (QuotientGroup.mk'_surjective K)
  let u : (N ⧸ center N) ≃* frattini (E ⧸ K) :=
    (QuotientGroup.quotientMulEquivOfEq hfker.symm).trans
      ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hfrattini))
  have hindex := (center N).card_mul_index
  rw [hN, hZ, Subgroup.index_eq_card] at hindex
  have hQ : Nat.card (N ⧸ center N) = 4 := by omega
  have hQ₂ : ∀ z : N ⧸ center N, z ^ 2 = 1 := by
    rcases order_four_models (N ⧸ center N) hQ with hcyc | hab
    · obtain ⟨v⟩ := hcyc
      let : IsCyclic (N ⧸ center N) := isCyclic_of_surjective v.symm v.symm.surjective
      exact (hNnc (isMulCommutative_of_isCyclic_quotient_center_self N)).elim
    · obtain ⟨v⟩ := hab
      intro z
      have hv : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a ^ 2 = 1 := by decide +kernel
      apply v.injective
      rw [map_pow, hv, map_one]
  have hΦcard : Nat.card (frattini (E ⧸ K)) = 4 := (Nat.card_congr u.toEquiv).symm.trans hQ
  have hΦ₂ (z : frattini (E ⧸ K)) : z ^ 2 = 1 := by
    apply u.symm.injective
    rw [map_pow, hQ₂, map_one]
  have hcentral := frattini_le_center_of_elementary_card_four
    (hE.of_surjective q (QuotientGroup.mk'_surjective K)) hΦcard hΦ₂
  have hfn : f n ∈ frattini (E ⧸ K) := hfrattini ▸ ⟨n, rfl⟩
  have hcomm : Commute (q g) (f n) := mem_center_iff.mp (hcentral hfn) (q g)
  have hfix : f (S.conjAct g n) = f n := by
    change q (S.inl (S.conjAct g n)) = f n
    rw [S.inl_conjAct_comm, map_mul, map_mul, map_inv]
    change q g * f n * (q g)⁻¹ = f n
    rw [hcomm.eq, mul_inv_cancel_right]
  have hd : S.conjAct g n / n ∈ f.ker := MonoidHom.mem_ker.mpr (by rw [map_div, hfix, div_self'])
  rw [hfker] at hd
  exact QuotientGroup.eq_iff_div_mem.mpr hd

/-- Pointwise fixation of the elementary center at the marked lifts
excludes the noncommutative order-32 Frattini kernel. -/
theorem false_of_noncommutative_order32_elementary_center_fixed_by_lifts {N E Q ι : Type}
    [Group N] [Group E] [Finite E] [Group Q] [LT ι]
    (S : GroupExtension N E Q) (x : ι → E) (hE : IsPGroup 2 E)
    (hΦ : S.inl.range = frattini E) (hword : Function.Surjective (elementaryExtensionWord S x))
    (hN : Nat.card N = 32) (hZ : Nat.card (center N) = 8) (hNnc : ¬ IsMulCommutative N)
    (hZ₂ : ∀ z : center N, z ^ 2 = 1)
    (hcenter : ∀ i (z : center N), S.conjAct (x i) (z : N) = (z : N)) : False :=
  false_of_noncommutative_order32_pointwise_elementary_center_chart S x hE hΦ hword
    hN hZ hNnc hZ₂ hcenter
    (fun i n => order32_frattini_central_quotient_action_trivial S hE hΦ hN hZ hNnc (x i) n)

end Erdos1160

/-- info: 'Erdos1160.order32_frattini_central_quotient_action_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order32_frattini_central_quotient_action_trivial

/-- info: 'Erdos1160.false_of_noncommutative_order32_elementary_center_fixed_by_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_noncommutative_order32_elementary_center_fixed_by_lifts
