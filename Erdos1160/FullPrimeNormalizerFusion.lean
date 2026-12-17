module

public import Erdos1160.Order1040SylowFixedPoints
public import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160

theorem exists_generator_involution_of_full_prime_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (P : Subgroup G) (hP : Nat.card P = p)
    (hN : Nat.card (normalizer (P : Set G)) = p * (p - 1))
    (hC : Nat.card (centralizer (P : Set G)) = p) :
    ∃ x t : G, orderOf x = p ∧ zpowers x = P ∧ centralizer ({x} : Set G) = zpowers x ∧
      (∀ a : ZMod p, a ≠ 0 → IsConj x (x ^ a.val)) ∧ orderOf t = 2 ∧
      t * x * t⁻¹ = x⁻¹ ∧ p - 1 ∣ Nat.card (centralizer ({t} : Set G)) := by
  classical
  let N := normalizer (P : Set G)
  let f := P.normalizerMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  have hPC : P ≤ centralizer (P : Set G) := by
    intro a ha
    exact mem_centralizer_iff.mpr (fun b hb => congrArg Subtype.val (mul_comm (⟨b,hb⟩ : P) ⟨a,ha⟩))
  have hself : centralizer (P : Set G) = P := (eq_of_le_of_card_ge hPC (hC.trans hP.symm).le).symm
  have hk : Nat.card f.ker = p := by
    change Nat.card P.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker,Nat.card_congr
      (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv,hC]
  have heq := f.ker.card_mul_index
  rw [hk,hN] at heq
  have hI : f.ker.index = p - 1 := Nat.eq_of_mul_eq_mul_left (by omega) heq
  have hcop : (Nat.card f.ker).Coprime f.ker.index := by
    rw [hk,hI]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨H,hH⟩ := exists_right_complement'_of_coprime hcop
  have hHcard : Nat.card H = p - 1 := hH.symm.index_eq_card.symm.trans hI
  let g := f.comp H.subtype
  have hg : Function.Injective g := by
    apply (MonoidHom.ker_eq_bot_iff g).mp
    apply eq_bot_iff.mpr
    intro u hu
    have hk' : u.val ∈ f.ker := hu
    have hh : u.val ∈ f.ker ⊓ H := ⟨hk',u.property⟩
    rw [hH.isCompl.inf_eq_bot] at hh
    exact Subtype.ext (mem_bot.mp hh)
  have haut : Nat.card (MulAut P) = p - 1 := by rw [IsCyclic.card_mulAut,hP,Nat.totient_prime (Fact.out : p.Prime)]
  have hsur := ((Nat.bijective_iff_injective_and_card g).mpr ⟨hg,hHcard.trans haut.symm⟩).surjective
  let : IsCyclic (ZMod (Nat.card P))ˣ := by rw [hP]; exact ZMod.isCyclic_units_prime Fact.out
  let e := IsCyclic.mulAutMulEquiv P
  let : IsCyclic H := isCyclic_of_injective (e.toMonoidHom.comp g) (e.injective.comp hg)
  let : IsMulCommutative H := (inferInstance : IsCyclic H).isMulCommutative
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  let x : G := z.val
  have hx : orderOf x = p := (Subgroup.orderOf_coe z).trans hz
  have hspan : zpowers x = P := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers,hx,hP]
  have hcx : centralizer ({x} : Set G) = zpowers x := by
    calc
      _ = centralizer (zpowers x : Set G) := by rw [zpowers_eq_closure,centralizer_closure]
      _ = _ := by rw [hspan,hself]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heven : 2 ∣ Nat.card H := by
    obtain ⟨j,hj⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    rw [hHcard]
    exact ⟨j, by omega⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 heven
  let t : G := u.val.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u.val).trans ((Subgroup.orderOf_coe u).trans hu)
  have htC : t ∉ centralizer (P : Set G) := by
    intro htC
    rw [hself] at htC
    have hd := P.orderOf_dvd_natCard htC
    rw [ht,hP] at hd
    exact ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).elim (by omega) (by omega)
  have hinv := (involution_centralizes_or_inverts_prime_subgroup P hP
    (show t ^ 2 = 1 from ht ▸ pow_orderOf_eq_one t) u.val.property).resolve_left htC
  let k : H →* G := N.subtype.comp H.subtype
  have hk' : Function.Injective k := N.subtype_injective.comp H.subtype_injective
  have hkc : k.range ≤ centralizer ({t} : Set G) := by
    rintro _ ⟨w,rfl⟩
    exact mem_centralizer_singleton_iff.mpr (congrArg k (mul_comm w u))
  have hd := card_dvd_of_le hkc
  have hR : Nat.card k.range = Nat.card H := Nat.card_congr (MonoidHom.ofInjective hk').toEquiv.symm
  rw [hR,hHcard] at hd
  refine ⟨x,t,hx,hspan,hcx,?_,ht,hinv x z.property,hd⟩
  intro a ha
  have hc : (Nat.card P).Coprime a.val := by
    rw [hP]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun d =>
      ha (by rw [← ZMod.natCast_zmod_val a]; exact (ZMod.natCast_eq_zero_iff _ _).mpr d))
  let φ : MulAut P := { (powCoprime hc : P ≃ P) with map_mul' := fun _ _ => mul_pow _ _ _ }
  obtain ⟨b,hb⟩ := hsur φ
  have hb' := congrArg (fun v : MulAut P => (v z).val) hb
  exact isConj_iff.mpr ⟨b.val.val,hb'⟩

end Erdos1160
