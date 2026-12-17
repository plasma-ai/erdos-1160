module

public import Erdos1160.HallOddConjugacy
public import Erdos1160.SemidirectNormalizerLift
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Normalizers of lifted Hall factors of order nine or fifteen

The preimage of the normal factor has the given odd part. Conjugacy of
its Hall subgroups therefore supplies the relative conjugations needed
to lift the whole quotient to the normalizer.
-/

@[expose] public section

namespace GroupExtension

private def preimageExtension {N E Q : Type*} [Group N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (I : Subgroup Q) :
    GroupExtension N (I.comap S.rightHom) I := by
  let R := I.comap S.rightHom
  let i := S.inl.codRestrict R (fun n => by
    change S.rightHom (S.inl n) ∈ I
    rw [S.rightHom_inl]
    exact I.one_mem)
  let f := (S.rightHom.comp R.subtype).codRestrict I (fun r => r.property)
  refine ⟨i, f, fun _ _ h => S.inl_injective (congrArg Subtype.val h), ?_, ?_⟩
  · ext r
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨n, rfl⟩
      exact Subtype.ext (S.rightHom_inl n)
    · intro hr
      have hm : (r : E) ∈ S.rightHom.ker :=
        MonoidHom.mem_ker.mpr (congrArg Subtype.val hr)
      rw [← S.range_inl_eq_ker_rightHom, MonoidHom.mem_range] at hm
      obtain ⟨n, hn⟩ := hm
      exact ⟨n, Subtype.ext hn⟩
  · intro q
    obtain ⟨e, he⟩ := S.rightHom_surjective (q : Q)
    have heI : S.rightHom e ∈ I := by rw [he]; exact q.property
    exact ⟨⟨e, heI⟩, Subtype.ext he⟩

private theorem exists_homomorphic_section_of_coprime_card {N E Q : Type*}
    [Group N] [Group E] [Group Q] (S : GroupExtension N E Q)
    (hcop : (Nat.card N).Coprime (Nat.card Q)) :
    ∃ a : Q →* E, ∀ q, S.rightHom (a q) = q := by
  let K := S.rightHom.ker
  let eQ : E ⧸ K ≃* Q :=
    QuotientGroup.quotientKerEquivOfSurjective S.rightHom S.rightHom_surjective
  have hi : K.index = Nat.card Q := Nat.card_congr eQ.toEquiv
  have hK : Nat.card K = Nat.card N := by
    change Nat.card S.rightHom.ker = Nat.card N
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (Equiv.ofInjective S.inl S.inl_injective)).symm
  have hcopK : (Nat.card K).Coprime K.index := by rwa [hK, hi]
  obtain ⟨L, hL⟩ := Subgroup.exists_left_complement'_of_coprime hcopK
  let e : Q ≃* L := eQ.symm.trans hL.QuotientMulEquiv
  refine ⟨L.subtype.comp e.toMonoidHom, fun q => ?_⟩
  change eQ (hL.QuotientMulEquiv.symm (hL.QuotientMulEquiv (eQ.symm q))) = q
  simp

variable {N E H T : Type*} [Group N] [Group E] [Group H] [Group T]
variable {φ : T →* MulAut H} {S : GroupExtension N E (H ⋊[φ] T)}

/-- At odd part nine or fifteen, the normalizer of a lifted normal Hall
factor maps onto the semidirect quotient. -/
theorem surjective_rightHom_normalizer_of_hall_nine_or_fifteen [Finite E] {n k : ℕ}
    (hk : k = 9 ∨ k = 15) (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = k)
    (α : H →* E) (hα : ∀ h, S.rightHom (α h) = SemidirectProduct.inl h) :
    Function.Surjective (S.rightHom.comp (Subgroup.normalizer (α.range : Set E)).subtype) := by
  let I := (SemidirectProduct.inl (φ := φ)).range
  let R := I.comap S.rightHom
  have hRn : R.Normal := by
    change ((SemidirectProduct.inl (φ := φ)).range.comap S.rightHom).Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hI : Nat.card I = k :=
    (Nat.card_congr (Equiv.ofInjective (SemidirectProduct.inl (φ := φ))
      SemidirectProduct.inl_injective)).symm.trans hH
  have hR : Nat.card R = 2 ^ n * k := by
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
  have hcα : Nat.card αR.range = k :=
    (Nat.card_congr (Equiv.ofInjective αR hαRinj)).symm.trans hH
  have hcβ : Nat.card βR.range = k :=
    (Nat.card_congr (Equiv.ofInjective βR hβRinj)).symm.trans hH
  obtain ⟨a, ha⟩ := Erdos1160.hall_odd_subgroups_conjugate_of_nine_or_fifteen
    hk hR αR.range βR.range hcα hcβ
  refine ⟨a, a.property, ?_⟩
  have hl : (αR.range.map (MulAut.conj a).toMonoidHom).map R.subtype =
      α.range.map (MulAut.conj (a : E)).toMonoidHom := by
    rw [← MonoidHom.range_comp, ← MonoidHom.range_comp, ← MonoidHom.range_comp]
    rfl
  have hr : βR.range.map R.subtype = α.range.map (MulAut.conj e).toMonoidHom := by
    rw [← MonoidHom.range_comp, ← MonoidHom.range_comp]
    rfl
  exact hl.symm.trans ((congrArg (fun L : Subgroup R => L.map R.subtype) ha).trans hr)

/-- Schur–Zassenhaus lifts the normal factor when its order is
coprime to the extension kernel. -/
theorem exists_normalLift_of_coprime_card (hcop : (Nat.card N).Coprime (Nat.card H)) :
    ∃ α : H →* E, ∀ h, S.rightHom (α h) = SemidirectProduct.inl h := by
  let I := (SemidirectProduct.inl (φ := φ)).range
  let R := I.comap S.rightHom
  have hI : Nat.card I = Nat.card H :=
    (Nat.card_congr (Equiv.ofInjective (SemidirectProduct.inl (φ := φ))
      SemidirectProduct.inl_injective)).symm
  have hcopI : (Nat.card N).Coprime (Nat.card I) := by rwa [hI]
  obtain ⟨β, hβ⟩ := exists_homomorphic_section_of_coprime_card (preimageExtension S I) hcopI
  refine ⟨R.subtype.comp (β.comp (SemidirectProduct.inl (φ := φ)).rangeRestrict), ?_⟩
  intro h
  exact congrArg Subtype.val (hβ ((SemidirectProduct.inl (φ := φ)).rangeRestrict h))

/-- For a finite extension by a 2-group, a semidirect quotient with
normal Hall factor of order nine or fifteen has a section whose
complement lifts all lie in one 2-subgroup. -/
theorem exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen
    [Finite E] {n k : ℕ} (hk : k = 9 ∨ k = 15) (hN : Nat.card N = 2 ^ n)
    (hH : Nat.card H = k) (hT : IsPGroup 2 T) :
    ∃ D : S.SemidirectSection, ∃ L : Subgroup E, IsPGroup 2 L ∧
      ∀ t, D.complementLift t ∈ L := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk2 : (2 : ℕ).Coprime k := by rcases hk with rfl | rfl <;> decide
  have hcop : (Nat.card N).Coprime (Nat.card H) := by
    rw [hN, hH]
    exact hk2.pow_left n
  obtain ⟨α, hα⟩ := exists_normalLift_of_coprime_card (S := S) hcop
  have hsurj := surjective_rightHom_normalizer_of_hall_nine_or_fifteen hk hN hH α hα
  obtain ⟨L, hL, _, _, D, _, hv⟩ :=
    exists_semidirectSection_with_complementLift_in_pSubgroup hT α hα hsurj
  exact ⟨D, L, hL, hv⟩

end GroupExtension

/-- info: 'GroupExtension.surjective_rightHom_normalizer_of_hall_nine_or_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.surjective_rightHom_normalizer_of_hall_nine_or_fifteen

/-- info: 'GroupExtension.exists_normalLift_of_coprime_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.exists_normalLift_of_coprime_card

/-- info: 'GroupExtension.exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen
