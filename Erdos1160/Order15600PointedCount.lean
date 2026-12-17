module

public import Erdos1160.Order15600RotationCount

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.Order15600

abbrev TransitivePair (s t : Ambient) :=
  ∀ i : Fin 52, ∃ g ∈ zpowers s ⊔ zpowers t, g 0 = i

private theorem model_centralizer (s t : Ambient) (a : centralizer ({s} : Set Ambient)) :
    model s (MulAut.conj a.val t) = model s t := by
  let e := MulAut.conj a.val
  have hs : e s = s := by
    change a.val * s * a.val⁻¹ = s
    rw [mem_centralizer_singleton_iff.mp a.property, mul_assoc, mul_inv_cancel, mul_one]
  have hm : (zpowers s ⊔ zpowers t).map e.toMonoidHom = zpowers s ⊔ zpowers (e t) := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, hs]
  exact ((cls_eq_iff _ _).mpr ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr hm)⟩).symm

private theorem pointed_injective {s t : Ambient} (htrans : TransitivePair s t)
    (u v : centralizer ({s} : Set Ambient))
    (he : MulAut.conj u.val t = MulAut.conj v.val t) (hzero : u.val 0 = v.val 0) : u = v := by
  let w := v.val⁻¹ * u.val
  have hw0 : w 0 = 0 := by
    change v.val.symm (u.val 0) = 0
    rw [hzero, Equiv.symm_apply_apply]
  have hws : w ∈ centralizer ({s} : Set Ambient) :=
    (centralizer ({s} : Set Ambient)).mul_mem ((centralizer _).inv_mem v.property) u.property
  have hwt : w * t = t * w := calc
    _ = v.val⁻¹ * MulAut.conj u.val t * u.val := by rw [MulAut.conj_apply]; dsimp [w]; group
    _ = _ := by rw [he, MulAut.conj_apply]; dsimp [w]; group
  have hall : zpowers s ⊔ zpowers t ≤ centralizer ({w} : Set Ambient) := sup_le
    (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp hws).symm))
    (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hwt.symm))
  have hw : w = 1 := by
    apply Equiv.ext
    intro i
    obtain ⟨g, hg, hi⟩ := htrans i
    have hh := congrArg (fun z : Ambient => z 0) (mem_centralizer_singleton_iff.mp (hall hg))
    simpa only [Perm.mul_apply, hw0, hi, Perm.one_apply] using hh.symm
  exact Subtype.ext (inv_mul_eq_one.mp hw).symm

theorem transitive_count {P : FiniteGrp.{0} → Prop} {n : ℕ} {s : Ambient}
    (hcover : ∀ c : classesWith P n, s.cycleType = Multiset.replicate 4 13 ∧
      ∃ y : Involutions, model s y.val = c.val ∧ TransitivePair s y.val) :
    gWith P n * 685464 ≤ Nat.card Involutions * 52 := by
  classical
  let C := classesWith P n
  let : Fintype C := (classesWith_finite P n).fintype
  by_cases hn : Nonempty C
  swap
  · let : IsEmpty C := not_nonempty_iff.mp hn
    have hz : gWith P n = 0 := (Nat.card_coe_set_eq C).symm.trans Nat.card_of_isEmpty
    simp [hz]
  let Z := centralizer ({s} : Set Ambient)
  have hZ : Nat.card Z = 685464 := by
    change Nat.card (centralizer ({s} : Set Ambient)) = _
    rw [Perm.nat_card_centralizer, (hcover hn.some).1, Fintype.card_fin]
    decide +kernel
  choose y hm ht using fun c : C => (hcover c).2
  let f (v : C × Z) : Involutions × Fin 52 :=
    (⟨MulAut.conj v.2.val (y v.1).val,
      (orderOf_injective (MulAut.conj v.2.val).toMonoidHom (MulAut.conj v.2.val).injective _).trans (y v.1).property⟩, v.2.val 0)
  have hmodel (v : C × Z) : model s (f v).1.val = v.1.val :=
    (model_centralizer _ _ v.2).trans (hm v.1)
  have hf : Function.Injective f := by
    rintro ⟨c, u⟩ ⟨d, v⟩ he
    have hc : c = d := Subtype.ext ((hmodel (c, u)).symm.trans
      ((congrArg (fun a : Involutions × Fin 52 => model s a.1.val) he).trans (hmodel (d, v))))
    subst d
    exact Prod.ext rfl (pointed_injective (ht c) u v (congrArg (fun a : Involutions × Fin 52 => a.1.val) he)
      (congrArg Prod.snd he))
  have h := Nat.card_le_card_of_injective f hf
  change C.ncard * 685464 ≤ _
  simpa only [Nat.card_prod, hZ, Nat.card_fin, Nat.card_coe_set_eq] using h

end Erdos1160.Order15600
