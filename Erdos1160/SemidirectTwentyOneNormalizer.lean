module

public import Erdos1160.HallTwentyOneConjugacy
public import Erdos1160.SemidirectHallNormalizer
import all Erdos1160.SemidirectHallNormalizer

/-! # Binary complement lifts above a normal factor of order twenty-one -/

@[expose] public section

namespace GroupExtension

variable {N E H T : Type*} [Group N] [Group E] [Group H] [Group T]
variable {φ : T →* MulAut H} {S : GroupExtension N E (H ⋊[φ] T)}

/-- At odd part twenty-one, the normalizer of a lifted normal Hall
factor maps onto the semidirect quotient. -/
theorem surjective_rightHom_normalizer_of_hall_twenty_one [Finite E] {n : ℕ}
    (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 21)
    (α : H →* E) (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h) :
    Function.Surjective (S.rightHom.comp (Subgroup.normalizer (α.range : Set E)).subtype) := by
  let I := (SemidirectProduct.inl (φ := φ)).range
  let R := I.comap S.rightHom
  have hRn : R.Normal := by
    change ((SemidirectProduct.inl (φ := φ)).range.comap S.rightHom).Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hI : Nat.card I = 21 :=
    (Nat.card_congr (Equiv.ofInjective (SemidirectProduct.inl (φ := φ))
      SemidirectProduct.inl_injective)).symm.trans hH
  have hR : Nat.card R = 2 ^ n * 21 := by
    have h := (Nat.card_congr (preimageExtension S I).normalizedSection.coordinateEquiv).symm
    rw [Nat.card_prod, hN, hI] at h
    exact h
  have hαmem (h : H) : α h ∈ R := by
    change S.rightHom (α h) ∈ I
    rw [hα]
    exact MonoidHom.mem_range.mpr ⟨h, rfl⟩
  have hαinj : Function.Injective α := by
    intro h j hh
    apply SemidirectProduct.inl_injective (φ := φ)
    rw [← hα h, ← hα j, hh]
  apply surjective_rightHom_normalizer_of_conjugate_lift α hα
  intro e
  let αR := α.codRestrict R hαmem
  let βR := ((MulAut.conj e).toMonoidHom.comp α).codRestrict R
    (fun h => hRn.conj_mem (α h) (hαmem h) e)
  have hαRinj : Function.Injective αR := fun _ _ h => hαinj (congrArg Subtype.val h)
  have hβRinj : Function.Injective βR := fun _ _ h =>
    hαinj ((MulAut.conj e).injective (congrArg Subtype.val h))
  have hcα : Nat.card αR.range = 21 :=
    (Nat.card_congr (Equiv.ofInjective αR hαRinj)).symm.trans hH
  have hcβ : Nat.card βR.range = 21 :=
    (Nat.card_congr (Equiv.ofInjective βR hβRinj)).symm.trans hH
  obtain ⟨a, ha⟩ := Erdos1160.hall_twenty_one_subgroups_conjugate
    hR αR.range βR.range hcα hcβ
  refine ⟨a, a.property, ?_⟩
  have hl : (αR.range.map (MulAut.conj a).toMonoidHom).map R.subtype =
      α.range.map (MulAut.conj (a : E)).toMonoidHom := by
    rw [← MonoidHom.range_comp, ← MonoidHom.range_comp, ← MonoidHom.range_comp]
    rfl
  have hr : βR.range.map R.subtype = α.range.map (MulAut.conj e).toMonoidHom := by
    rw [← MonoidHom.range_comp, ← MonoidHom.range_comp]
    rfl
  exact hl.symm.trans ((congrArg (fun L : Subgroup R => L.map R.subtype) ha).trans hr)


theorem exists_semidirectSection_with_complementLift_in_two_subgroup_of_twenty_one
    [Finite E] {n : ℕ} (hN : Nat.card N = 2 ^ n)
    (hH : Nat.card H = 21) (hT : IsPGroup 2 T) :
    ∃ D : S.SemidirectSection, ∃ L : Subgroup E, IsPGroup 2 L ∧
      ∀ t, D.complementLift t ∈ L := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk2 : (2 : ℕ).Coprime 21 := by decide
  have hcop : (Nat.card N).Coprime (Nat.card H) := by
    rw [hN, hH]
    exact hk2.pow_left n
  obtain ⟨α, hα⟩ := exists_normalLift_of_coprime_card (S := S) hcop
  have hsurj := surjective_rightHom_normalizer_of_hall_twenty_one hN hH α hα
  obtain ⟨L, hL, _, _, D, _, hv⟩ :=
    exists_semidirectSection_with_complementLift_in_pSubgroup hT α hα hsurj
  exact ⟨D, L, hL, hv⟩

end GroupExtension
