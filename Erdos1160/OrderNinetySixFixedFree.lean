module

public import Erdos1160.DihedralRotationNormal
public import Erdos1160.DihedralThreeLifts
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.ThreePointDihedral

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- A group of order ninety-six with a nonnormal Sylow two subgroup and
sixteen Sylow three subgroups splits over a kernel of order sixteen. The
rotation of the dihedral quotient fixes only the identity in the kernel. -/
theorem order_ninety_six_split_fixed_free {G : Type} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 96)
    (htwo : ¬ HasNormalSylowTwo (FiniteGrp.of G))
    (hthree : Nat.card (Sylow 3 G) = 16) :
    ∃ K : FiniteGrp.{0}, Nat.card K = 16 ∧
      ∃ ψ : DihedralGroup 3 →* MulAut K,
        (∀ k : K, ψ (.r 1) k = k → k = 1) ∧ Nonempty (G ≃* K ⋊[ψ] DihedralGroup 3) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  have hG' : Nat.card G = 3 * 2 ^ 5 := hG
  obtain ⟨_, hK, ⟨e⟩⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG'
    (fun h => htwo ⟨P, h⟩)
  obtain ⟨e'⟩ := threePointPermMulEquivDihedral
  let K := (P : Subgroup G).normalCore
  let S := extensionOfQuotient K (e.trans e')
  obtain ⟨r, s, hr, hs, hr3, hsr⟩ :=
    odd_part_three_dihedral_lifts S.rightHom S.rightHom_surjective hG'
  let d : S.DihedralLifts := ⟨r, s, hr, hs, hr3, hsr⟩
  let R := Subgroup.zpowers r
  have hRcard : Nat.card R = 3 := d.card_zpowers_rotation
  have hRindex : R.index = 32 := by
    have h := R.index_mul_card
    rw [hRcard, hG] at h
    omega
  have hRgp : IsPGroup 3 R := IsPGroup.of_card (n := 1) (by simpa using hRcard)
  let T : Sylow 3 G := hRgp.toSylow (by rw [hRindex]; decide)
  let L := Subgroup.normalizer (R : Set G)
  have hLindex : L.index = 16 := T.card_eq_index_normalizer.symm.trans hthree
  have hLcard : Nat.card L = 6 := by
    have h := L.index_mul_card
    rw [hLindex, hG] at h
    omega
  have hrL : r ∈ L := Subgroup.le_normalizer (Subgroup.mem_zpowers _)
  have hsL : s ∈ L := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj s).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (s * r * s⁻¹) = R
    rw [hsr, Subgroup.zpowers_inv]
  have hdL (q : DihedralGroup 3) : d.toSection q ∈ L := by
    cases q with
    | r i => exact L.pow_mem hrL i.val
    | sr i => exact L.mul_mem hsL (L.pow_mem hrL i.val)
  let p := S.rightHom.comp L.subtype
  have hp : Function.Surjective p := fun q => ⟨⟨d.toSection q, hdL q⟩,
    d.toSection.rightInverse_rightHom q⟩
  have hp' : Function.Bijective p :=
    (Nat.bijective_iff_surjective_and_card p).mpr ⟨hp,
      hLcard.trans (by rw [DihedralGroup.nat_card])⟩
  let i : L ≃* DihedralGroup 3 := MulEquiv.ofBijective p hp'
  let j : S.Splitting :=
    ⟨L.subtype.comp i.symm.toMonoidHom, fun q => i.apply_symm_apply q⟩
  have hj : j (.r 1) = r := by
    have h : i ⟨r, hrL⟩ = .r 1 := hr
    exact congrArg Subtype.val (i.symm_apply_eq.mpr h.symm)
  refine ⟨FiniteGrp.of K, hK, j.conjAct, ?_, ⟨j.semidirectProductMulEquiv.symm⟩⟩
  change ∀ k : K, j.conjAct (.r 1) k = k → k = 1
  intro k hk
  have hk' : S.conjAct r k = k := by
    change S.conjAct (j (.r 1)) k = k at hk
    rwa [hj] at hk
  have hc : r * S.inl k * r⁻¹ = S.inl k := by
    rw [← S.inl_conjAct_comm (e := r) (n := k), hk']
  have hcomm : r * S.inl k = S.inl k * r := mul_inv_eq_iff_eq_mul.mp hc
  have hmem : S.inl k ∈ L := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj (S.inl k)).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (S.inl k * r * (S.inl k)⁻¹) = R
    rw [← hcomm, mul_inv_cancel_right]
  apply S.inl_injective
  have hkL : (⟨S.inl k, hmem⟩ : L) = 1 := hp'.injective (by
    change S.rightHom (S.inl k) = p 1
    rw [S.rightHom_inl, map_one])
  exact (congrArg Subtype.val hkL).trans (map_one S.inl).symm

end Erdos1160

/-- info: 'Erdos1160.order_ninety_six_split_fixed_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_ninety_six_split_fixed_free
