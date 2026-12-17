module

public import Erdos1160.PrimeOrderPermutationInventory
public import Erdos1160.Classes

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.Order15600

abbrev Ambient := Perm (Fin 52)
abbrev Involutions := {y : Ambient // orderOf y = 2}

noncomputable def model (s t : Ambient) :=
  cls (FiniteGrp.of ↥(zpowers s ⊔ zpowers t))

noncomputable def representative (k : Fin 4) : Ambient := by
  classical
  exact if h : ∃ s : Ambient, s.cycleType = Multiset.replicate (k.val + 1) 13 then h.choose else 1

theorem representative_conj (s : Ambient) (hs : orderOf s = 13) :
    ∃ k : Fin 4, IsConj s (representative k) := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have ht := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hle := s.sum_cycleType_le
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hle
  have hpos := Perm.card_cycleType_pos.mpr (show s ≠ 1 by rintro rfl; simp at hs)
  let k : Fin 4 := ⟨s.cycleType.card - 1, by omega⟩
  have hk : k.val + 1 = s.cycleType.card := by change s.cycleType.card - 1 + 1 = _; omega
  have h : ∃ g : Ambient, g.cycleType = Multiset.replicate (k.val + 1) 13 := ⟨s, hk ▸ ht⟩
  refine ⟨k, Perm.isConj_iff_cycleType_eq.mpr ?_⟩
  rw [representative, dite_eq_left h, h.choose_spec, hk]
  exact ht

private theorem rotation_injective {s t : Ambient} (hs : orderOf s = 13) (hn : ¬ s * t = t * s) :
    Function.Injective (fun u : zpowers s => MulAut.conj u.val t) := by
  let Q := zpowers s
  let K := (centralizer ({t} : Set Ambient)).subgroupOf Q
  have hQ : Nat.card Q = 13 := (Nat.card_zpowers s).trans hs
  have hK : Nat.card K = 1 := by
    have h := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (hQ ▸ K.card_subgroup_dvd_card)
    apply h.resolve_right
    intro he
    have ht : K = ⊤ := K.eq_top_of_card_eq (he.trans hQ.symm)
    have hm : (⟨s, mem_zpowers s⟩ : Q) ∈ K := ht ▸ mem_top _
    exact hn (mem_centralizer_singleton_iff.mp hm)
  intro a b he
  change MulAut.conj a.val t = MulAut.conj b.val t at he
  have hcomm : (b.val⁻¹ * a.val) * t = t * (b.val⁻¹ * a.val) := calc
    _ = b.val⁻¹ * MulAut.conj a.val t * a.val := by rw [MulAut.conj_apply]; group
    _ = _ := by rw [he, MulAut.conj_apply]; group
  have hk : b⁻¹ * a ∈ K := mem_centralizer_singleton_iff.mpr hcomm
  have heq : b⁻¹ * a = 1 := mem_bot.mp (K.card_eq_one.mp hK ▸ hk)
  simpa [← mul_assoc] using congrArg (fun u : Q => b * u) heq

private theorem model_rotated (s t : Ambient) (a : zpowers s) :
    model s (MulAut.conj a.val t) = model s t := by
  let e := MulAut.conj a.val
  have hs : e s = s := by
    change a.val * s * a.val⁻¹ = s
    have hcomm : a.val * s = s * a.val := by
      obtain ⟨i, hi⟩ := a.property
      rw [← hi]
      exact ((Commute.refl s).zpow_left i).eq
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hm : (zpowers s ⊔ zpowers t).map e.toMonoidHom = zpowers s ⊔ zpowers (e t) := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, hs]
  exact ((cls_eq_iff _ _).mpr ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr hm)⟩).symm

theorem thirteen_mul_le {P : FiniteGrp.{0} → Prop} {n : ℕ}
    (hcover : ∀ c : classesWith P n, ∃ (k : Fin 4) (y : Involutions),
      orderOf (representative k) = 13 ∧ ¬ representative k * y.val = y.val * representative k ∧
      model (representative k) y.val = c.val) :
    gWith P n * 13 ≤ 4 * Nat.card Involutions := by
  classical
  let C := classesWith P n
  let : Fintype C := (classesWith_finite P n).fintype
  choose k y hs hn hm using hcover
  let Q (c : C) := zpowers (representative (k c))
  let f (u : Σ c : C, Q c) : Fin 4 × Involutions :=
    (k u.1, ⟨MulAut.conj u.2.val (y u.1).val,
      (orderOf_injective (MulAut.conj u.2.val).toMonoidHom (MulAut.conj u.2.val).injective _).trans (y u.1).property⟩)
  have hmodel (u : Σ c : C, Q c) : model (representative (f u).1) (f u).2.val = u.1.val :=
    (model_rotated _ _ u.2).trans (hm u.1)
  have hf : Function.Injective f := by
    rintro ⟨c, a⟩ ⟨d, b⟩ he
    have hc : c = d := Subtype.ext ((hmodel ⟨c, a⟩).symm.trans
      ((congrArg (fun v : Fin 4 × Involutions => model (representative v.1) v.2.val) he).trans (hmodel ⟨d, b⟩)))
    subst d
    have hj := congrArg (fun v : Fin 4 × Involutions => v.2.val) he
    exact congrArg (Sigma.mk c) (rotation_injective (hs c) (hn c) hj)
  have hcard (c : C) : Nat.card (Q c) = 13 := (Nat.card_zpowers _).trans (hs c)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma, Nat.card_prod, Nat.card_fin] at h
  simp_rw [hcard] at h
  simpa [C, gWith, Nat.card_eq_fintype_card] using h

end Erdos1160.Order15600
