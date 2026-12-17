module

public import Erdos1160.QuaternionFrattiniObstruction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# The Frattini subgroup of the quaternion conjugation image

If the automorphism group of a quaternion Frattini subgroup has order
divisible by three, the ambient conjugation image has order at most
eight. The image of the Frattini subgroup would be an elementary abelian
subgroup of order four. A group of this order and rank cannot have that
Frattini subgroup.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem isCyclic_of_rank_le_one {G : Type*} [Group G] [Finite G]
    (hr : Group.rank G ≤ 1) : IsCyclic G := by
  classical
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec G
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp (hs ▸ hr)
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, top_unique ?_⟩
  rw [← hgen, closure_le]
  intro y hy
  have he := Finset.mem_singleton.mp (hx hy)
  rw [he]
  exact mem_zpowers x

/-- A quaternion Frattini subgroup cannot admit an automorphism of order
three. The ambient conjugation image would be cyclic and its Frattini
subgroup would have at least four elements of exponent dividing two. -/
theorem frattini_not_quaternion_of_three_dvd_mulAut {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (h3 : 3 ∣ Nat.card (MulAut (frattini G))) :
    ¬ Nonempty (QuaternionGroup 2 ≃* frattini G) := by
  rintro ⟨e⟩
  let Q := QuaternionGroup 2
  let H := frattini G
  let f : G →* MulAut H := MulAut.conjNormal
  let I := f.range
  let : Finite (MulAut H) := Finite.of_injective (fun a : MulAut H => (a : H → H))
    DFunLike.coe_injective
  let s : Q →* I := f.rangeRestrict.comp (H.subtype.comp e.toMonoidHom)
  have hI : IsPGroup 2 I := hG.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨k, hk⟩ := hI.exists_card_eq
  have hiDvd : Nat.card I ∣ Nat.card (MulAut H) := I.card_subgroup_dvd_card
  have hcop : Nat.Coprime 3 (Nat.card I) := by
    rw [hk]
    exact (by decide : Nat.Coprime 3 2).pow_right _
  have hAut : Nat.card (MulAut H) ≤ 24 :=
    (Nat.card_congr (MulAut.congr e).toEquiv).symm.trans_le card_mulAut_quaternion_two_le
  have hIcard : Nat.card I ≤ 8 := by
    have h := Nat.le_of_dvd (Nat.card_pos (α := MulAut H))
      (hcop.mul_dvd_of_dvd_of_dvd h3 hiDvd)
    omega
  have hsAct (a b : Q) : ((s a : I) : MulAut H) (e b) = e (a * b * a⁻¹) := by
    apply Subtype.ext
    change (e a : G) * (e b : G) * (e a : G)⁻¹ = _
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  have hsKer : s.ker = center Q := by
    ext a
    rw [MonoidHom.mem_ker, mem_center_iff]
    constructor
    · intro ha b
      have he : e (a * b * a⁻¹) = e b :=
        (hsAct a b).symm.trans (congrArg (fun u : I => (u : MulAut H) (e b)) ha)
      exact (mul_inv_eq_iff_eq_mul.mp (e.injective he)).symm
    · intro ha
      apply Subtype.ext
      apply MulEquiv.ext
      intro h
      obtain ⟨b, rfl⟩ := e.surjective h
      rw [show ((s a : I) : MulAut H) (e b) = e (a * b * a⁻¹) from hsAct a b]
      exact congrArg e (mul_inv_eq_iff_eq_mul.mpr (ha b).symm)
  have hsRange : s.range = frattini I := by
    have hm := map_frattini_of_surjective_isPGroup_two hG f.rangeRestrict
      f.rangeRestrict_surjective
    rw [← hm]
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (e x).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      change f.rangeRestrict (e (e.symm ⟨x, hx⟩) : G) = f.rangeRestrict x
      rw [e.apply_symm_apply]
  have hQ : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hPhi : 4 ≤ Nat.card (frattini I) := by
    have hmul := card_ker_mul_card_range s
    rw [hsKer, hsRange] at hmul
    have hmul' : Nat.card (center (QuaternionGroup 2)) * Nat.card (frattini I) = 8 :=
      hmul.trans hQ
    have hle := Nat.mul_le_mul_right (Nat.card (frattini I)) card_center_quaternion_two_le
    have h : 8 ≤ 2 * Nat.card (frattini I) := hmul'.symm.trans_le hle
    omega
  have hr : Group.rank I ≤ 1 := by
    by_contra! hr
    have hQ := (frattini I).card_eq_card_quotient_mul_card_subgroup
    rw [card_frattini_quotient_two_pow_rank hI] at hQ
    have hpow : 4 ≤ (2 : ℕ) ^ Group.rank I :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ Group.rank I by omega)
    have hle := (Nat.mul_le_mul hpow hPhi).trans (hQ.symm.trans_le hIcard)
    norm_num at hle
  let : IsCyclic I := isCyclic_of_rank_le_one hr
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (frattini I))
  have ha₂ : a ^ 2 = 1 := by
    have haRange : (a : I) ∈ s.range := hsRange.symm ▸ a.property
    obtain ⟨b, hb⟩ := haRange
    apply Subtype.ext
    change (a : I) ^ 2 = 1
    rw [← hb, ← map_pow]
    apply MonoidHom.mem_ker.mp
    rw [hsKer]
    exact quaternion_eight_square_mem_center b
  have hdvd := orderOf_dvd_iff_pow_eq_one.mpr ha₂
  rw [ha] at hdvd
  exact (by decide : ¬ 4 ≤ 2) (hPhi.trans (Nat.le_of_dvd (by decide) hdvd))

end Erdos1160

/-- info: 'Erdos1160.frattini_not_quaternion_of_three_dvd_mulAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_not_quaternion_of_three_dvd_mulAut
