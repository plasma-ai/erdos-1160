module

public import Erdos1160.RepeatedPrimeCycleNormalizer
import Mathlib.GroupTheory.Perm.Fin

/-! # An even order-four normalizer element for five cycles of length eleven -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order4928

private abbrev Letter := Unit ⊕ (Fin 5 × Fin 11)

private def eleven : Perm Letter :=
  (1 : Perm Unit).sumCongr (Equiv.prodCongrRight fun _ : Fin 5 => finRotate 11)

private def reflect : Perm (Fin 11) := Fin.revPerm

private def four : Perm Letter :=
  (1 : Perm Unit).sumCongr ((Equiv.prodCongrLeft fun _ : Fin 11 => Fin.cycleRange (3 : Fin 5)) *
    (Equiv.prodCongrRight fun _ : Fin 5 => reflect))

private theorem four_even : Perm.sign four = 1 := by
  have h : Perm.sign reflect = -1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    decide +kernel
  rw [four, Perm.sign_sumCongr, map_one, one_mul, map_mul, Perm.sign_prodCongrLeft,
    Perm.sign_prodCongrRight]
  simp only [Fin.sign_cycleRange, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h]
  decide +kernel

private theorem eleven_order : orderOf eleven = 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply orderOf_eq_prime
  · ext x
    exact (by decide +kernel : ∀ i : Letter, (eleven ^ 11) i = i) x
  · intro h
    exact (by decide +kernel : eleven (Sum.inr (0, 0)) ≠ Sum.inr (0, 0)) (congrFun (congrArg DFunLike.coe h) (Sum.inr (0, 0)))

private theorem four_order : orderOf four = 4 := by
  have h4 : four ^ 4 = 1 := by
    ext x
    exact (by decide +kernel : ∀ i : Letter, (four ^ 4) i = i) x
  have h2 : four ^ 2 ≠ 1 := fun h =>
    (by decide +kernel : (four ^ 2) (Sum.inr (0, 0)) ≠ Sum.inr (0, 0)) (congrFun (congrArg DFunLike.coe h) (Sum.inr (0, 0)))
  have hd := orderOf_dvd_iff_pow_eq_one.mpr h4
  have hn := mt orderOf_dvd_iff_pow_eq_one.mp h2
  have h : ∀ d ∈ (4 : ℕ).divisors, ¬ d ∣ 2 → d = 4 := by decide
  exact h _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hn

private theorem four_normalizes : four ∈ normalizer (zpowers eleven : Set (Perm Letter)) := by
  have h : four * eleven * four⁻¹ = eleven⁻¹ := by
    ext x
    exact (by decide +kernel : ∀ i : Letter, (four * eleven * four⁻¹) i = eleven⁻¹ i) x
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change zpowers (four * eleven * four⁻¹) = _
  rw [h, zpowers_inv]

private theorem fixed_eleven (i : Letter) : eleven i = i ↔ i = Sum.inl () :=
  (by decide +kernel : ∀ j : Letter, eleven j = j ↔ j = Sum.inl ()) i

private theorem cycle_type_eleven {X : Type*} [Fintype X] [DecidableEq X]
    (s : Perm X) (hs : orderOf s = 11) (hX : Fintype.card X = 56)
    (hfix : Nat.card (Function.fixedPoints s) = 1) : s.cycleType = Multiset.replicate 5 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ht := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hsum := s.sum_cycleType_le
  rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, hX] at hfix
  rw [hX] at hsum
  have hm : s.cycleType.sum = 55 := by omega
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul] at hm
  have hsize : s.cycleType.card = 5 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 11) hm
  simpa only [hsize] using ht

theorem exists_even_order_four_normalizer {X : Type*} [Fintype X] [DecidableEq X]
    (s : Perm X) (hs : orderOf s = 11) (hX : Fintype.card X = 56)
    (hfix : Nat.card (Function.fixedPoints s) = 1) :
    ∃ w ∈ normalizer (zpowers s : Set (Perm X)), Perm.sign w = 1 ∧ orderOf w = 4 := by
  let e : X ≃ Letter := Fintype.equivOfCardEq (hX.trans (by decide))
  let f := e.permCongrHom
  have hf : Function.Injective f := e.permCongr.injective
  have ht : (f s).cycleType = Multiset.replicate 5 11 := by
    apply cycle_type_eleven _ ((orderOf_injective f.toMonoidHom hf s).trans hs) (by decide)
    have E : Function.fixedPoints s ≃ Function.fixedPoints (f s) :=
      e.subtypeEquiv fun x => by
        change s x = x ↔ e (s (e.symm (e x))) = e x
        simp
    exact (Nat.card_congr E.symm).trans hfix
  have hefix : Function.fixedPoints eleven = {Sum.inl ()} := by ext; exact fixed_eleven _
  have he := cycle_type_eleven eleven eleven_order (by decide) (by rw [hefix]; simp)
  obtain ⟨a, ha⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq (he.trans ht.symm))
  let v := MulAut.conj a four
  have hv : v ∈ normalizer (zpowers (f s) : Set (Perm Letter)) := by
    rw [← ha]
    change v ∈ normalizer (zpowers (MulAut.conj a eleven) : Set (Perm Letter))
    have hm := MonoidHom.map_zpowers (MulAut.conj a).toMonoidHom eleven
    change (zpowers eleven).map _ = zpowers (MulAut.conj a eleven) at hm
    rw [← hm]
    exact Subgroup.le_normalizer_map _ ⟨four, four_normalizes, rfl⟩
  refine ⟨e.symm.permCongr v, ?_, ?_, ?_⟩
  · have hm : (zpowers (f s)).map e.symm.permCongrHom = zpowers s := by
      rw [MonoidHom.map_zpowers]
      congr 1
      ext x
      simp [f, Equiv.permCongr_apply]
    rw [← hm]
    exact Subgroup.le_normalizer_map _ ⟨v, hv, rfl⟩
  · simp [Equiv.Perm.sign_permCongr, v, MulAut.conj_apply, four_even]
  · exact (orderOf_injective e.symm.permCongrHom.toMonoidHom e.symm.permCongr.injective v).trans
      ((orderOf_injective (MulAut.conj a).toMonoidHom (MulAut.conj a).injective four).trans four_order)

end Erdos1160.Order4928
