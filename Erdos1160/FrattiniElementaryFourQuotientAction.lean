module

public import Erdos1160.ElementaryFrattiniCardFour

import Erdos1160.FrattiniQuotientStructure

/-!
# Elementary order-four quotients of Frattini kernels

If the ambient group preserves the kernel of a map from its Frattini
subgroup onto the Klein four group, its action on that quotient is trivial.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

/-- The action fixes an elementary order-four quotient of the Frattini
kernel when the quotient map has an invariant kernel. -/
theorem frattini_extension_fixes_elementary_four_quotient {N E Q V : Type}
    [Group N] [Group E] [Finite E] [Group Q] [Group V]
    (S : GroupExtension N E Q) (hE : IsPGroup 2 E) (hΦ : S.inl.range = frattini E)
    (π : N →* V) (hπ : Function.Surjective π) (hV : Nat.card V = 4)
    (hV₂ : ∀ z : V, z ^ 2 = 1)
    (hstable : ∀ (g : E) (z : N), π z = 1 → π (S.conjAct g z) = 1)
    (g : E) (n : N) : π (S.conjAct g n) = π n := by
  let K := π.ker.map S.inl
  let : K.Normal := ⟨fun _ hx a => by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [← S.inl_conjAct_comm]
    exact mem_map_of_mem S.inl (MonoidHom.mem_ker.mpr (hstable a z (MonoidHom.mem_ker.mp hz)))⟩
  let q := QuotientGroup.mk' K
  let f := q.comp S.inl
  have hfker : f.ker = π.ker := by
    ext z
    rw [MonoidHom.mem_ker]
    change (S.inl z : E ⧸ K) = 1 ↔ z ∈ π.ker
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨w, hw, he⟩
      exact (S.inl_injective he) ▸ hw
    · exact mem_map_of_mem S.inl
  have hfrattini : f.range = frattini (E ⧸ K) := by
    change (q.comp S.inl).range = _
    rw [MonoidHom.range_comp, hΦ]
    exact map_frattini_of_surjective_isPGroup_two hE q (QuotientGroup.mk'_surjective K)
  let u : V ≃* frattini (E ⧸ K) :=
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hfker.symm).trans
        ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hfrattini)))
  have hΦcard : Nat.card (frattini (E ⧸ K)) = 4 := (Nat.card_congr u.toEquiv).symm.trans hV
  have hΦ₂ (z : frattini (E ⧸ K)) : z ^ 2 = 1 := by
    apply u.symm.injective
    rw [map_pow, hV₂, map_one]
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
  rw [hfker, MonoidHom.mem_ker, map_div, div_eq_one] at hd
  exact hd

end Erdos1160

/-- info: 'Erdos1160.frattini_extension_fixes_elementary_four_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_extension_fixes_elementary_four_quotient
