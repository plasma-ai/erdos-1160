module

public import Erdos1160.Order6300ClassCover
import Erdos1160.ConjugacyPairImageBound
import Erdos1160.InvolutionPairClassBound
import Erdos1160.External.Burnside.ClassFunction

@[expose] public section

open Subgroup

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem false_of_order6300_small_centralizers (G : FiniteGrp.{0}) (hG : Nat.card G = 6300)
    (P : Sylow 5 G) (T : Sylow 3 G) (Q : Sylow 7 G) (t : G) (ht : orderOf t = 2)
    (hinv : InvertsSubgroup t P) (hfus : ∀ y : G, orderOf y = 2 → IsConj t y)
    (hsmall : Nat.card (centralizer ({t} : Set G)) ≤ 12) (hn : Nat.card (Sylow 5 G) = 126)
    (hti : ∀ R : Sylow 5 G, R ≠ P → P.toSubgroup ⊓ R.toSubgroup = ⊥)
    (h2N : 2 ∣ Nat.card (normalizer (Q : Set G))) (hQ : Nat.card (centralizer (Q : Set G)) ≤ 21) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hP : Nat.card P = 25 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 252) hG (by decide)).1
  have hT : Nat.card T = 9 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 700) hG (by decide)).1
  let A := {a : P // a ≠ 1}
  let f5 (a : A) := ConjClasses.mk (a.val : G)
  have ha : Nat.card A ≤ 25 := hP ▸ Nat.card_le_card_of_injective (fun a : A => a.val) Subtype.val_injective
  have hf5 := two_mul_card_range_le_of_other_in_fiber f5 (by
    intro a
    refine ⟨⟨a.val⁻¹, inv_ne_one.mpr a.property⟩, ?_, ?_⟩
    · intro he
      have hi : a.val⁻¹ = a.val := congrArg Subtype.val he
      have hs : a.val * a.val = 1 := (congrArg (a.val * ·) hi.symm).trans (mul_inv_cancel _)
      have hd := orderOf_dvd_of_pow_eq_one ((pow_two _).trans hs)
      have ho := Nat.dvd_gcd hd (show orderOf a.val ∣ 25 from hP ▸ orderOf_dvd_natCard a.val)
      exact a.property (orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho))
    · exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t, hinv _ a.val.property⟩)).symm)
  let C := centralizer (Q : Set G)
  let N := normalizer (Q : Set G)
  let W := {a : C // 7 ∣ orderOf (a : G)}
  let f7 (a : W) := ConjClasses.mk (a.val : G)
  have hw : Nat.card W ≤ 21 := (Nat.card_le_card_of_injective (fun a : W => a.val) Subtype.val_injective).trans hQ
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 h2N
  have hvo : orderOf (v : G) = 2 := (Subgroup.orderOf_coe v).trans hv
  have hND : N ≤ normalizer (C : Set G) :=
    (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer (Q : Set G))).mp
      (normal_subgroupOf_centralizer_normalizer _)
  have hf7 := two_mul_card_range_le_of_other_in_fiber f7 (by
    intro a
    let y : G := a.val
    let z := MulAut.conj (v : G) y
    have hmem : z ∈ C := (mem_normalizer_iff.mp (hND v.property) y).mp a.val.property
    have ho : orderOf z = orderOf y := (MulAut.conj (v : G)).orderOf_eq y
    refine ⟨⟨⟨z, hmem⟩, ho ▸ a.property⟩, ?_, (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨(v : G), rfl⟩)).symm⟩
    intro he
    have hf : (v : G) * y * (v : G)⁻¹ = y := congrArg (fun a : W => (a.val : G)) he
    let D := centralizer ({(v : G)} : Set G)
    have h7D : 7 ∣ Nat.card D := a.property.trans (D.orderOf_dvd_natCard (show y ∈ D from
      mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hf).symm))
    have h2D : 2 ∣ Nat.card D := hvo ▸ D.orderOf_dvd_natCard (show (v : G) ∈ D from mem_centralizer_singleton_iff.mpr rfl)
    have h14 := Nat.le_of_dvd Nat.card_pos ((by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2D h7D)
    have hD : Nat.card D ≤ 12 := (Subgroup.card_centralizer_eq_of_isConj (hfus v hvo)).symm.le.trans hsmall
    omega)
  let I := centralizer ({t} : Set G) ⊕ (Set.range f5 ⊕ (T ⊕ Set.range f7))
  let code : I → ConjClasses G := Sum.elim (fun y => ConjClasses.mk (y : G))
    (Sum.elim Subtype.val (Sum.elim (fun y : T => ConjClasses.mk (y : G)) Subtype.val))
  have hc : Function.Surjective code := by
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    rcases order6300_conjugacy_cover G hG P T Q t hn hti hfus x with ⟨a, ha'⟩ | ⟨a, an, ha'⟩ | ⟨a, ha'⟩ | ⟨a, h7, ha'⟩
    · exact ⟨Sum.inl a, (ConjClasses.mk_eq_mk_iff_isConj.mpr ha').symm⟩
    · exact ⟨Sum.inr (Sum.inl ⟨_, ⟨⟨a, an⟩, rfl⟩⟩), (ConjClasses.mk_eq_mk_iff_isConj.mpr ha').symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl a)), (ConjClasses.mk_eq_mk_iff_isConj.mpr ha').symm⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨_, ⟨⟨a, h7⟩, rfl⟩⟩)), (ConjClasses.mk_eq_mk_iff_isConj.mpr ha').symm⟩
  have hclasses := Nat.card_le_card_of_surjective code hc
  simp only [I, Nat.card_sum, hT] at hclasses
  have h43 : Nat.card (ConjClasses G) ≤ 43 := by omega
  let B := (ConjClasses.mk t).carrier
  let j (y : B) : {x : G // orderOf x = 2} := by
    refine ⟨y.val, ?_⟩
    have hy := ConjClasses.mem_carrier_iff_mk_eq.mp y.property
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hy)
    change MulAut.conj g y.val = t at hg
    exact ((MulAut.conj g).orderOf_eq y.val).symm.trans ((congrArg orderOf hg).trans ht)
  have hj : Function.Injective j := fun a b he => Subtype.ext (congrArg (fun z : {x : G // orderOf x = 2} => z.val) he)
  have hsize := (ConjClasses.nat_card_carrier_mul_card_centralizer t).trans hG
  have hmin : 6300 ≤ Nat.card B * 12 := hsize.symm.le.trans (Nat.mul_le_mul_left _ hsmall)
  have h525 : 525 ≤ Nat.card {x : G // orderOf x = 2} := (show 525 ≤ Nat.card B by omega).trans (Nat.card_le_card_of_injective j hj)
  have hI := card_involutions_sq_le_card_classes_mul_card G
  rw [hG] at hI
  have hx := ((Nat.pow_le_pow_left h525 2).trans hI).trans (Nat.mul_le_mul_right 6300 h43)
  omega

end Erdos1160.SeedThirteen
