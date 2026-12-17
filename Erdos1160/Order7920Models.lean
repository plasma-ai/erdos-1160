module

public import Erdos1160.Order7920MarkedAction
public import Erdos1160.Order7920MatchingTransport
public import Erdos1160.Order7920SmallIndex
import all Erdos1160.Order3960RadicalQuotients

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order7920

variable {A : Type} [Group A] [Finite A]

abbrev marker (Q : Sylow 5 A) (z : A) := toPermHom A (MarkedSpace Q) z

abbrev Partner (Q : Sylow 5 A) (z : A) :=
  {_t : Mover (marker Q z) // orderOf (marker Q z) = 5 ∧ Nat.card (MarkedSpace Q) = 144 ∧
    Nat.card (Function.fixedPoints (marker Q z)) = 4}

theorem partner_card (Q : Sylow 5 A) (z : A) :
    Nat.card (Partner Q z) ≤ 7817067139045715332031250 := by
  classical
  by_cases h : Nonempty (Partner Q z)
  · have hh := h.some.property
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (card_mover _ hh.1 hh.2.1 hh.2.2)
  · let : IsEmpty (Partner Q z) := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem model_or_small (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7920)
    (P : Sylow 11 G) (m : A ≃* normalizer (P : Set G)) (Q : Sylow 5 A)
    (z : A) (hz : orderOf z = 5) (hqz : zpowers z = Q.toSubgroup) :
    (∃ t : Partner Q z,
      Nonempty (G ≃* ↥((toPermHom A (MarkedSpace Q)).range ⊔ zpowers t.val.val.val))) ∨
      ∃ c : SmallCode, Nonempty (G ≃* ↥(smallGroup c)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let M := normalizer (P : Set G)
  let S := MarkedSpace Q
  obtain ⟨e,he,hfix⟩ := marked_action G hg P m Q
  let u := toPermHom G (Sylow 11 G)
  let f := e.symm.permCongrHom.toMonoidHom.comp u
  have hX := (eleven G hg P).2.1
  have hfi : Function.Injective f := e.symm.permCongrHom.injective.comp
    (injective_sylow_action_of_simple (by rw [hX]; decide))
  have fe (g : G) (x : S) : e (f g x) = g • e x := e.apply_symm_apply _
  have hma (a : A) : f (m a : G) = toPermHom A S a := Equiv.ext (fun x =>
    e.injective ((fe _ _).trans (he a x).symm))
  have hM : M.map f = (toPermHom A S).range := by
    ext p
    constructor
    · rintro ⟨g,hgm,rfl⟩
      refine ⟨m.symm ⟨g,hgm⟩,?_⟩
      rw [← hma,m.apply_symm_apply]
    · rintro ⟨a,rfl⟩
      exact ⟨m a,(m a).property,hma a⟩
  let q : G := m z
  have hq : orderOf q = 5 := (Subgroup.orderOf_coe (m z)).trans ((m.orderOf_eq z).trans hz)
  let C := zpowers q
  have hc : Nat.card C = 5 := (Nat.card_zpowers _).trans hq
  let W := (IsPGroup.of_card (p := 5) (n := 1) (show Nat.card C = 5^1 from hc)).toSylow
    (show ¬ 5 ∣ C.index by rw [C.index_eq_card_div,hg,hc]; decide)
  let K := normalizer (W : Set G)
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (five G hg W).2.2
  have ht' := (Subgroup.orderOf_coe t).trans ht
  rcases generator_or_small_index G hg P (t : G) ht' with hgen | ⟨H,hH,hi⟩
  swap
  · exact Or.inr (small_cover G hg H hH hi)
  have hqF : f q = marker Q z := hma z
  have hWF : W.toSubgroup.map f = zpowers (marker Q z) := by
    change (zpowers q).map f = _
    rw [MonoidHom.map_zpowers,hqF]
  have htN : f t ∈ normalizer (zpowers (marker Q z) : Set (Perm S)) := by
    rw [← hWF]
    exact Subgroup.le_normalizer_map f (Subgroup.mem_map_of_mem f t.property)
  have hfree (x : S) : f t x ≠ x := by
    intro hx
    have heq := fe t x
    rw [hx] at heq
    have hm := (eleven G hg (e x)).2.2.1
    have hd := (normalizer (e x : Set G)).orderOf_dvd_natCard (Sylow.smul_eq_iff_mem_normalizer.mp heq.symm)
    rw [ht',hm] at hd
    exact (by decide : ¬ 2 ∣ 55) hd
  have hfixed : Function.fixedPoints (marker Q z) = fixedPoints Q S := by
    ext x
    constructor
    · intro hx
      have hz' : z ∈ stabilizer A x := hx
      have hle : Q.toSubgroup ≤ stabilizer A x := hqz ▸ zpowers_le.mpr hz'
      exact mem_fixedPoints.mpr fun a => hle a.property
    · intro hx
      exact mem_fixedPoints.mp hx ⟨z,hqz ▸ mem_zpowers z⟩
  let v : Partner Q z := ⟨⟨⟨f t,by rw [← map_pow,← ht',pow_orderOf_eq_one,map_one],hfree⟩,htN⟩,
    hqF ▸ (orderOf_injective f hfi q).trans hq,(Nat.card_congr e).trans hX,hfixed ▸ hfix⟩
  have hr : f.range = (toPermHom A S).range ⊔ zpowers (f t) := by
    rw [← Subgroup.map_top,← hgen,Subgroup.map_sup,hM,MonoidHom.map_zpowers]
  exact Or.inl ⟨v,⟨(MonoidHom.ofInjective hfi).trans (MulEquiv.subgroupCongr hr)⟩⟩

end Erdos1160.Order7920
