module

public import Erdos1160.RelativeSylowExtensionCount
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Relative extension data from a quotient and a coprime subgroup
-/

@[expose] public section

namespace Erdos1160

variable {E Q : Type} [Group E] [Group Q]

private def quotientOnPreimage (f : E →* Q) (I : Subgroup Q) : I.comap f →* I :=
  (f.comp (I.comap f).subtype).codRestrict I fun x => x.property

private theorem quotientOnPreimage_surjective {f : E →* Q} (hf : Function.Surjective f)
    (I : Subgroup Q) : Function.Surjective (quotientOnPreimage f I) := by
  intro x
  obtain ⟨e, he⟩ := hf x.val
  have heI : e ∈ I.comap f := by
    rw [Subgroup.mem_comap, he]
    exact x.property
  exact ⟨⟨e, heI⟩, Subtype.ext he⟩

private def quotientOnPreimageKerEquiv (f : E →* Q) (I : Subgroup Q) :
    (quotientOnPreimage f I).ker ≃* f.ker where
  toFun x := ⟨x.val.val, congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)⟩
  invFun x := by
    have hx := MonoidHom.mem_ker.mp x.property
    exact ⟨⟨x.val, by rw [Subgroup.mem_comap, hx]; exact I.one_mem⟩,
      MonoidHom.mem_ker.mpr (Subtype.ext hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem exists_coprime_quotient_lift [Finite E] (f : E →* Q)
    (hf : Function.Surjective f) (H : Subgroup Q) (hcop : (Nat.card f.ker).Coprime (Nat.card H)) :
    ∃ lift : H →* E, f.comp lift = H.subtype := by
  let R := H.comap f
  let p := quotientOnPreimage f H
  have hp : Function.Surjective p := quotientOnPreimage_surjective hf H
  let eQ : R ⧸ p.ker ≃* H := QuotientGroup.quotientKerEquivOfSurjective p hp
  have hidx : p.ker.index = Nat.card H := Nat.card_congr eQ.toEquiv
  have hK : Nat.card p.ker = Nat.card f.ker :=
    Nat.card_congr (quotientOnPreimageKerEquiv f H).toEquiv
  have hc : (Nat.card p.ker).Coprime p.ker.index := by rwa [hidx, hK]
  obtain ⟨L, hL⟩ := Subgroup.exists_left_complement'_of_coprime hc
  let e : H ≃* L := eQ.symm.trans hL.QuotientMulEquiv
  refine ⟨R.subtype.comp (L.subtype.comp e.toMonoidHom), ?_⟩
  ext x
  change (eQ (hL.QuotientMulEquiv.symm (hL.QuotientMulEquiv (eQ.symm x)))).val = x.val
  simp

/-- A binary kernel and coprime quotient subgroup yield the relative chart
over the preimage of a selected quotient subgroup. -/
theorem exists_relativeSylowExtension_of_coprime [Finite E] (f : E →* Q)
    (hf : Function.Surjective f) (T H : Subgroup Q)
    (hcop : (Nat.card f.ker).Coprime (Nat.card H)) :
    ∃ p : (T.comap f) →* T, Function.Surjective p ∧
      Nonempty (p.ker ≃* f.ker) ∧ Nonempty (RelativeSylowExtension T H p E) := by
  let p := quotientOnPreimage f T
  let e := quotientOnPreimageKerEquiv f T
  let i := (T.comap f).subtype
  obtain ⟨lift, hlift⟩ := exists_coprime_quotient_lift f hf H hcop
  refine ⟨p, quotientOnPreimage_surjective hf T, ⟨e⟩, ⟨?_⟩⟩
  let S : GroupExtension f.ker E Q :=
    { inl := f.ker.subtype
      rightHom := f
      inl_injective := Subtype.val_injective
      range_inl_eq_ker_rightHom := Subgroup.range_subtype _
      rightHom_surjective := hf }
  exact ⟨changeKernel e S, i, lift, rfl, rfl, hlift⟩

namespace RelativeSylowExtension

variable {P P' : Type} [Group P] [Group P'] {T H : Subgroup Q} {f : P →* T}

/-- An isomorphism of the prescribed first factor transports its kernel. -/
def changeLeftKer (e : P' ≃* P) :
    (f.comp e.toMonoidHom).ker ≃* f.ker where
  toFun x := ⟨e x.val, x.property⟩
  invFun x := ⟨e.symm x.val, MonoidHom.mem_ker.mpr (by
    change f (e (e.symm x.val)) = 1
    rw [e.apply_symm_apply]
    exact MonoidHom.mem_ker.mp x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (e.map_mul x.val y.val)

/-- Reidentify the prescribed first factor by an isomorphism. -/
def changeLeft (e : P' ≃* P) (d : RelativeSylowExtension T H f E) :
    RelativeSylowExtension T H (f.comp e.toMonoidHom) E := by
  refine ⟨changeKernel (changeLeftKer (f := f) e) d.extension,
    d.left.comp e.toMonoidHom, d.right, ?_, ?_, d.right_quotient⟩
  · ext x
    change d.extension.inl ⟨e x.val, x.property⟩ = d.left (e x.val)
    rw [d.inl_eq]
    rfl
  · ext x
    exact DFunLike.congr_fun d.left_quotient (e x)

end RelativeSylowExtension

end Erdos1160

/-- info: 'Erdos1160.exists_relativeSylowExtension_of_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_relativeSylowExtension_of_coprime
