module

public import Erdos1160.SemidirectNormalizerLift

/-!
# Normalizing lifts of a prime-power normal factor

A Sylow subgroup of the preimage lifts the odd factor. Frattini's argument
then shows that its normalizer still maps onto the whole quotient.
-/

@[expose] public section

namespace GroupExtension

variable {N E H B : Type*} [Group N] [Group E] [Group H] [Group B]
variable {φ : B →* MulAut H} {S : GroupExtension N E (H ⋊[φ] B)}

/-- A prime-power normal factor lifts to a subgroup whose normalizer maps
onto the full quotient when the kernel has order coprime to the prime. -/
theorem exists_primePower_normalLift_with_surjective_normalizer [Finite E]
    {p : ℕ} [Fact p.Prime] (hN : (Nat.card N).Coprime p) (hH : IsPGroup p H) :
    ∃ α : H →* E, (∀ h, S.rightHom (α h) = SemidirectProduct.inl h) ∧
      Function.Surjective (S.rightHom.comp (Subgroup.normalizer (α.range : Set E)).subtype) := by
  let ι : H →* H ⋊[φ] B := SemidirectProduct.inl
  let I := ι.range
  let R := I.comap S.rightHom
  let : I.Normal := by
    change (SemidirectProduct.inl (φ := φ)).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let : R.Normal := inferInstance
  let f : R →* I := (S.rightHom.comp R.subtype).codRestrict I fun x => x.property
  have hf : Function.Surjective f := by
    intro h
    obtain ⟨x, hx⟩ := S.rightHom_surjective (h : H ⋊[φ] B)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change S.rightHom x ∈ I
    rw [hx]
    exact h.property
  have hI : IsPGroup p I := hH.of_surjective ι.rangeRestrict (MonoidHom.rangeRestrict_surjective ι)
  let P : Sylow p R := default
  have hPmap : P.toSubgroup.map f = ⊤ :=
    ((P.mapSurjective hf).is_maximal' (hI.to_subgroup ⊤) le_top).symm
  let L := P.toSubgroup.map R.subtype
  have hLmap : L.map S.rightHom = I := by
    rw [show L = P.toSubgroup.map R.subtype from rfl, Subgroup.map_map]
    change P.toSubgroup.map (I.subtype.comp f) = I
    rw [← Subgroup.map_map, hPmap, Subgroup.map_top, I.range_subtype]
  have hker : Nat.card S.rightHom.ker = Nat.card N := by
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (Equiv.ofInjective S.inl S.inl_injective)).symm
  have hdisj : Disjoint L S.rightHom.ker := by
    obtain ⟨s, hs⟩ := (P.isPGroup'.map R.subtype).exists_card_eq
    exact Subgroup.disjoint_of_coprime_natCard (by rw [hs, hker]; exact (hN.pow_right s).symm)
  let fL : L →* I := (S.rightHom.comp L.subtype).codRestrict I fun x =>
    hLmap ▸ Subgroup.mem_map_of_mem S.rightHom x.property
  have hfLinj : Function.Injective fL := by
    apply (fL.ker_eq_bot_iff).mp
    apply bot_unique
    intro x hx
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    apply Subgroup.disjoint_def.mp hdisj x.property
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  have hfLsurj : Function.Surjective fL := by
    intro h
    have hh : (h : H ⋊[φ] B) ∈ L.map S.rightHom := hLmap.symm ▸ h.property
    obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hh
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let e := MulEquiv.ofBijective fL ⟨hfLinj, hfLsurj⟩
  let α := L.subtype.comp (e.symm.toMonoidHom.comp ι.rangeRestrict)
  have hα (h : H) : S.rightHom (α h) = ι h :=
    congrArg Subtype.val (e.apply_symm_apply (ι.rangeRestrict h))
  have hαrange : α.range = L := by
    rw [show α = L.subtype.comp (e.symm.toMonoidHom.comp ι.rangeRestrict) from rfl,
      MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (e.symm.surjective.comp
        (MonoidHom.rangeRestrict_surjective ι)), Subgroup.map_top, L.range_subtype]
  refine ⟨α, hα, ?_⟩
  rw [hαrange, ← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype]
  have htop : Subgroup.normalizer (L : Set E) ⊔ R = ⊤ := P.normalizer_sup_eq_top
  have hRmap : R.map S.rightHom = I :=
    Subgroup.map_comap_eq_self_of_surjective S.rightHom_surjective I
  have hle : R.map S.rightHom ≤ (Subgroup.normalizer (L : Set E)).map S.rightHom := by
    rw [hRmap, ← hLmap]
    exact Subgroup.map_mono Subgroup.le_normalizer
  have h := congrArg (Subgroup.map S.rightHom) htop
  rwa [Subgroup.map_sup, sup_of_le_left hle,
    Subgroup.map_top_of_surjective S.rightHom S.rightHom_surjective] at h

/-- The complement lifts can all be taken in one binary subgroup of the
normalizer of the lifted odd factor. -/
theorem exists_semidirectSection_with_complementLift_in_two_subgroup_of_odd_pGroup
    [Finite E] {p : ℕ} [Fact p.Prime] (hN : (Nat.card N).Coprime p)
    (hH : IsPGroup p H) (hB : IsPGroup 2 B) :
    ∃ D : S.SemidirectSection, ∃ L : Subgroup E, IsPGroup 2 L ∧
      L ≤ Subgroup.normalizer (D.normalLift.range : Set E) ∧
      L.map S.rightHom = (SemidirectProduct.inr (φ := φ)).range ∧
      ∀ b, D.complementLift b ∈ L := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨α, hα, hsurj⟩ := exists_primePower_normalLift_with_surjective_normalizer (S := S) hN hH
  obtain ⟨L, hL, hLN, hmap, D, hD, hLift⟩ :=
    exists_semidirectSection_with_complementLift_in_pSubgroup hB α hα hsurj
  exact ⟨D, L, hL, hD.symm ▸ hLN, hmap, hLift⟩

end GroupExtension

/-- info: 'GroupExtension.exists_semidirectSection_with_complementLift_in_two_subgroup_of_odd_pGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.exists_semidirectSection_with_complementLift_in_two_subgroup_of_odd_pGroup
