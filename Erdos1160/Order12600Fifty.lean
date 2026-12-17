module

public import Erdos1160.Order6300RegularFive
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.Order2520MoverGeneration
import all Erdos1160.RegularPrimeGeneratorModel
import all Erdos1160.Order3960RadicalQuotients

@[expose] public section

open Equiv Subgroup MulAction Erdos1160.SeedThirteen

namespace Erdos1160.Order12600

def Fifty (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ Nat.card (Sylow 7 G) = 50 ∧ Nat.card (Sylow 5 G) = 126 ∧
    ∀ H : Subgroup G, H ≠ ⊤ → 42 < H.index

private theorem generator (G : FiniteGrp.{0}) (hG : Nat.card G = 12600) (h : Fifty G)
    (P : Sylow 5 G) (hP : Nat.card P = 25) :
    ∃ t : G, orderOf t = 2 ∧ P.toSubgroup ⊔ zpowers t = ⊤ := by
  let : IsSimpleGroup G := h.1
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let N := normalizer (P : Set G)
  have hi : N.index = 126 := P.card_eq_index_normalizer.symm.trans h.2.2.1
  have hN : N ≠ ⊤ := by intro he; rw [he,index_top] at hi; contradiction
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  obtain ⟨t,ht,hout⟩ := Order2520.exists_involution_outside N hN a ha
  refine ⟨t,ht,?_⟩
  let K := P.toSubgroup ⊔ zpowers t
  by_contra hne
  have hPK : P.toSubgroup ≤ K := le_sup_left
  have htK : t ∈ K := (show zpowers t ≤ K from le_sup_right) (mem_zpowers t)
  have htP : (t • P).toSubgroup ≤ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact K.mul_mem (K.mul_mem htK (hPK hx)) (K.inv_mem htK)
  have hlarge : 275 ≤ Nat.card K := by
    by_contra! hh
    exact hout (Sylow.smul_eq_iff_mem_normalizer.mp (sylow_five_eq_in_small_subgroup hh hP hPK htP).symm)
  have h25 : 25 ∣ Nat.card K := hP ▸ card_dvd_of_le hPK
  have hidx := h.2.2.2 K hne
  have he := K.card_mul_index.trans hG
  obtain ⟨k,hk⟩ := h25
  have hd : K.index ∣ 504 := by
    refine ⟨k,?_⟩
    rw [hk,Nat.mul_assoc] at he
    rw [Nat.mul_comm]
    omega
  have htest : ∀ i ∈ socleFactoredDivisors 504, 42 < i → 12600 < 275 * i := by decide +kernel
  exact (not_lt_of_ge ((Nat.mul_le_mul_right K.index hlarge).trans_eq he))
    (htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩) hidx)

private theorem regular_coordinates {P X : Type} [Group P] [MulAction P X] [Finite P] [Finite X]
    (hP : Nat.card P = 25) (hX : Nat.card X = 50) (hfree : ∀ x : X, Function.Injective (· • x : P → X)) :
    ∃ e : Fin 2 × P ≃ X, ∀ (i : Fin 2) (p r : P), e (i,p*r) = p • e (i,r) := by
  classical
  let Ω := orbitRel.Quotient P X
  let F (v : Ω × P) := v.2 • v.1.out
  have hq (i : Ω) (p : P) : (Quotient.mk'' (p • i.out) : Ω) = i :=
    (Quotient.sound' (show orbitRel P X (p • i.out) i.out from ⟨p,rfl⟩)).trans i.out_eq'
  have hf : Function.Bijective F := by
    constructor
    · rintro ⟨i,p⟩ ⟨j,q⟩ he
      have hh := congrArg (Quotient.mk'' : X → Ω) he
      have hij : i = j := (hq i p).symm.trans (hh.trans (hq j q))
      subst j
      exact Prod.ext rfl (hfree i.out he)
    · intro x
      let i : Ω := Quotient.mk'' x
      obtain ⟨p,hp⟩ := (Quotient.exact' i.out_eq'.symm : orbitRel P X x i.out)
      exact ⟨(i,p),hp⟩
  let b := Equiv.ofBijective F hf
  have hcard := Nat.card_congr b
  rw [Nat.card_prod,hP,hX] at hcard
  let j := (Finite.equivFin Ω).trans (finCongr (show Nat.card Ω = 2 by omega))
  refine ⟨(j.symm.prodCongr (Equiv.refl P)).trans b,?_⟩
  intro i p r
  exact mul_smul p r _

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem fifty_le : gWith Fifty 12600 ≤ 55773991210684685678209231738519550 := by
  classical
  let Y := Fin 2 × Fin 25
  let X := {t : Perm Y // orderOf t = 2}
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = 25}
  let : Finite C := (classes_finite 25).to_subtype
  have hrep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = 25 ∧ cls R = c.val := by
    obtain ⟨R,hR,he⟩ := c.property
    exact ⟨R,hR,he⟩
  let R (c : C) := (hrep c).choose
  let e (c : C) : R c ≃ Fin 25 := (Finite.equivFin (R c)).trans (finCongr (hrep c).choose_spec.1)
  let D (c : C) : R c →* Perm Y :=
    { toFun := fun r => (Equiv.refl (Fin 2)).prodCongr (regularHom (e c) r)
      map_one' := by ext v <;> simp
      map_mul' := by intro r s; ext v <;> simp [Perm.mul_apply] }
  let code (v : C × X) := cls (FiniteGrp.of ↥((D v.1).range ⊔ zpowers v.2.val))
  have hc : classesWith Fifty 12600 ⊆ Set.range code := by
    rintro _ ⟨G,⟨hG,h⟩,rfl⟩
    let : IsSimpleGroup G := h.1
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    let P : Sylow 5 G := default
    have hP : Nat.card P = 25 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 504) hG (by decide)).1
    have hfree (Q : Sylow 7 G) : Function.Injective (· • Q : P → Sylow 7 G) := by
      intro a b he
      let z := b⁻¹ * a
      have hfix : (z : G) • Q = Q := by
        change (b.val⁻¹ * a.val) • Q = Q
        rw [mul_smul,show a.val • Q = b.val • Q from he,inv_smul_smul]
      have hN := (normalizer (Q : Set G)).card_mul_index
      rw [← Q.card_eq_index_normalizer,h.2.1,hG] at hN
      have hd : orderOf (z : G) ∣ 25 := hP ▸ P.toSubgroup.orderOf_dvd_natCard z.property
      have hd' := (normalizer (Q : Set G)).orderOf_dvd_natCard (Sylow.smul_eq_iff_mem_normalizer.mp hfix)
      have heq : (z : G) = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 25 252) hd
        ((show Nat.card (normalizer (Q : Set G)) = 252 by omega) ▸ hd'))
      exact (inv_mul_eq_one.mp (show b⁻¹ * a = 1 from Subtype.ext heq)).symm
    obtain ⟨b,hb⟩ := regular_coordinates hP h.2.1 hfree
    obtain ⟨t,ht,hgen⟩ := generator G hG h P hP
    let c : C := ⟨cls (FiniteGrp.of P),FiniteGrp.of P,hP,rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff _ _).mp (hrep c).choose_spec.2.symm
    change P ≃* R c at u
    let w : Sylow 7 G ≃ Y := b.symm.trans ((Equiv.refl (Fin 2)).prodCongr (u.toEquiv.trans (e c)))
    let f := w.permCongrHom.toMonoidHom.comp (toPermHom G (Sylow 7 G))
    have hf : Function.Injective f := w.permCongrHom.injective.comp
      (injective_sylow_action_of_simple (by rw [h.2.1]; decide))
    have hmap (p : P) : f p = D c (u p) := by
      apply Equiv.ext
      intro v
      obtain ⟨x,rfl⟩ := w.surjective v
      obtain ⟨⟨i,r⟩,rfl⟩ := b.surjective x
      have hw (i : Fin 2) (r : P) : w (b (i,r)) = (i,e c (u r)) := by
        change ((Equiv.refl (Fin 2)).prodCongr (u.toEquiv.trans (e c))) (b.symm (b (i,r))) = _
        rw [b.symm_apply_apply]
        rfl
      change w ((p : G) • w.symm (w (b (i,r)))) = ((w (b (i,r))).1,e c (u p * (e c).symm (w (b (i,r))).2))
      rw [w.symm_apply_apply,show (p : G) • b (i,r) = b (i,p*r) from (hb i p r).symm,hw,hw]
      simp
    have hD : P.toSubgroup.map f = (D c).range := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨u ⟨x,hx⟩,(hmap ⟨x,hx⟩).symm⟩
      · rintro ⟨r,rfl⟩
        obtain ⟨p,rfl⟩ := u.surjective r
        exact ⟨p,p.property,hmap p⟩
    let y : X := ⟨f t,(orderOf_injective f hf _).trans ht⟩
    have he := congrArg (Subgroup.map f) hgen
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,← MonoidHom.range_eq_map,hD] at he
    exact ⟨(c,y),((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr he.symm)⟩).symm⟩
  have hx : Nat.card X ≤ 27886995605342342839104615869259775 := by
    let a : Y ≃ Fin 50 := (Finite.equivFin Y).trans (finCongr (by simp [Y] : Nat.card Y = 50))
    let u (x : X) : {z : Perm (Fin 50) // orderOf z = 2} :=
      ⟨a.permCongrHom x.val,(orderOf_injective a.permCongrHom.toMonoidHom a.permCongrHom.injective _).trans x.property⟩
    have hh := card_prime_order_permutations_le_type_sum (d := 50) Nat.prime_two
    simp_rw [Perm.card_of_cycleType,Fintype.card_fin] at hh
    exact (Nat.card_le_card_of_injective u (fun _ _ he => Subtype.ext (a.permCongrHom.injective
      (congrArg Subtype.val he)))).trans (hh.trans (by decide +kernel))
  have hC : Nat.card C = 2 := (Nat.card_coe_set_eq C).trans (g_prime_sq Nat.prime_five)
  exact (Set.ncard_le_ncard hc (Set.finite_range _)).trans ((Nat.card_le_card_of_surjective _
    Set.rangeFactorization_surjective).trans ((Nat.card_prod C X).le.trans ((Nat.mul_le_mul hC.le hx).trans_eq (by decide))))

end Erdos1160.Order12600

/-- info: 'Erdos1160.Order12600.fifty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order12600.fifty_le
