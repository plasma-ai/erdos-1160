module

public import Mathlib.GroupTheory.Sylow

import Erdos1160.ConjugacyActionIncidence
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Involution incidences at order 1980

A single involution centralizes each Sylow eleven subgroup. The centralizing
incidences determine its centralizer order. The normalizing incidences give an
odd permutation on the Sylow eleven subgroups.
-/

@[expose] public section

open Equiv Subgroup
open scoped BigOperators Pointwise

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 11)]

omit [Finite G] [Fact (Nat.Prime 11)] in
private theorem order1980_card_conjugate_involutions (t : G) (ht : orderOf t = 2)
    (hconj : ∀ x y : G, orderOf x = 2 → orderOf y = 2 → IsConj x y) (R : G → Prop) :
    Nat.card {x : G // IsConj t x ∧ R x} = Nat.card {x : G // orderOf x = 2 ∧ R x} := by
  have hord (x : G) : IsConj t x ↔ orderOf x = 2 := by
    refine ⟨?_, hconj t x ht⟩
    intro hx
    obtain ⟨g, hg⟩ := isConj_iff.mp hx
    have h := (MulAut.conj g).orderOf_eq t
    change orderOf (g * t * g⁻¹) = orderOf t at h
    rw [hg] at h
    exact h.trans ht
  exact Nat.card_congr ((Equiv.refl G).subtypeEquiv fun x => and_congr (hord x) Iff.rfl)

omit [Finite G] [Fact (Nat.Prime 11)] in
private theorem order1980_centralizer_sylow_iff (t : G) (P : Sylow 11 G) :
    t ∈ centralizer (P : Set G) ↔ (P : Subgroup G) ≤ centralizer ({t} : Set G) := by
  rw [mem_centralizer_iff]
  constructor
  · intro h z hz
    exact mem_centralizer_singleton_iff.mpr (h z hz)
  · intro h z hz
    exact mem_centralizer_singleton_iff.mp (h hz)

omit [Finite G] [Fact (Nat.Prime 11)] in
private theorem order1980_centralizer_move (g t : G) (P : Sylow 11 G) :
    t ∈ centralizer (P : Set G) ↔ MulAut.conj g t ∈ centralizer ((g • P : Sylow 11 G) : Set G) := by
  rw [Sylow.coe_smul, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [MulAut.smul_def, map_mul] using congrArg (MulAut.conj g) (h z hz)
  · intro h y hy
    apply (MulAut.conj g).injective
    simpa only [map_mul] using
      h (MulAut.conj g y) (Set.smul_mem_smul_set_iff.mpr hy)

omit [Finite G] [Fact (Nat.Prime 11)] in
private theorem order1980_normalizer_move (g t : G) (P : Sylow 11 G) :
    t ∈ normalizer (P : Set G) ↔ MulAut.conj g t ∈ normalizer ((g • P : Sylow 11 G) : Set G) := by
  rw [← Sylow.smul_eq_iff_mem_normalizer, ← Sylow.smul_eq_iff_mem_normalizer]
  have h : MulAut.conj g t • (g • P) = g • (t • P) := by
    simp only [MulAut.conj_apply, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
  rw [h]
  exact ((MulAction.toPerm g).injective.eq_iff).symm

private theorem order1980_centralizing_sylow_card (hG : Nat.card G = 1980) (t : G)
    (hpos : 0 < Nat.card {P : Sylow 11 G // t ∈ centralizer (P : Set G)}) :
    Nat.card {P : Sylow 11 G // t ∈ centralizer (P : Set G)} =
      Nat.card (Sylow 11 (centralizer ({t} : Set G))) := by
  classical
  let C := centralizer ({t} : Set G)
  let X := {P : Sylow 11 G // t ∈ centralizer (P : Set G)}
  let f (P : X) : Sylow 11 C := P.val.subtype ((order1980_centralizer_sylow_iff t P.val).mp P.property)
  have hP (P : Sylow 11 G) : Nat.card P = 11 := by
    rw [P.card_eq_multiplicity, hG]
    decide +kernel
  obtain ⟨P⟩ := (Nat.card_pos_iff.mp hpos).1
  have hfP : Nat.card (f P) = 11 :=
    (Nat.card_congr (subgroupOfEquivOfLe
      ((order1980_centralizer_sylow_iff t P.val).mp P.property)).toEquiv).trans (hP P.val)
  have hQ (Q : Sylow 11 C) : Nat.card Q = 11 := by
    rw [Q.card_eq_multiplicity, ← (f P).card_eq_multiplicity]
    exact hfP
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro L R h
    exact Subtype.ext (Sylow.subtype_injective h)
  · intro Q
    let K := (Q : Subgroup C).map C.subtype
    have hK : Nat.card K = 11 := (card_map_of_injective C.subtype_injective).trans (hQ Q)
    let P' : Sylow 11 G := Sylow.ofCard K (by rw [hK, hG]; decide +kernel)
    have hP' : (P' : Subgroup G) ≤ C := map_subtype_le _
    refine ⟨⟨P', (order1980_centralizer_sylow_iff t P').mpr hP'⟩, Sylow.ext ?_⟩
    change K.comap C.subtype = (Q : Subgroup C)
    exact comap_map_eq_self_of_injective C.subtype_injective _

omit [Finite G] [Fact (Nat.Prime 11)] in
private theorem order1980_involution_centralizer_ne_top [IsSimpleGroup G]
    (hG : Nat.card G = 1980) (t : G) (ht : orderOf t = 2) :
    centralizer ({t} : Set G) ≠ ⊤ := by
  intro htop
  have hz : t ∈ center G := mem_center_iff.mpr fun g => by
    apply mem_centralizer_singleton_iff.mp
    rw [htop]
    exact Subgroup.mem_top g
  let K := zpowers t
  let : K.Normal := normal_of_le_center (zpowers_le.mpr hz)
  have hK : Nat.card K = 2 := (Nat.card_zpowers t).trans ht
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht'
  · rw [hb, card_bot] at hK
    omega
  · rw [ht', card_top, hG] at hK
    omega

/-- A simple group of order 1980 cannot have the indicated involution counts
in its Sylow eleven normalizers and centralizers. -/
theorem order1980_simple_false_of_involution_counts [IsSimpleGroup G]
    (hG : Nat.card G = 1980) (hS : Nat.card (Sylow 11 G) = 45)
    (hconj : ∀ x y : G, orderOf x = 2 → orderOf y = 2 → IsConj x y)
    (hcent : ∀ P : Sylow 11 G, Nat.card {t : G // orderOf t = 2 ∧ t ∈ centralizer (P : Set G)} = 1)
    (hnorm : ∀ P : Sylow 11 G, Nat.card {t : G // orderOf t = 2 ∧ t ∈ normalizer (P : Set G)} = 23) :
    False := by
  classical
  let P : Sylow 11 G := default
  obtain ⟨⟨t, ht, _⟩, _⟩ := Nat.card_eq_one_iff_exists.mp (hcent P)
  let C := centralizer ({t} : Set G)
  have hstabilizer : Nat.card (MulAction.stabilizer G P) = 44 := by
    rw [P.stabilizer_eq_normalizer]
    have h := (normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hS, hG] at h
    omega
  have hi := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (S : Sylow 11 G) => x ∈ centralizer (S : Set G)) order1980_centralizer_move t P
  rw [order1980_card_conjugate_involutions t ht hconj, hcent P, one_mul, hstabilizer] at hi
  have hp : 0 < Nat.card {S : Sylow 11 G // t ∈ centralizer (S : Set G)} :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hi; exact Nat.card_pos.ne' hi
  rw [order1980_centralizing_sylow_card hG t hp] at hi
  have hd : Nat.card (Sylow 11 C) ∣ 45 := by
    have h := C.card_subgroup_dvd_card
    rw [hi, mul_comm _ 44, hG, show 1980 = 44 * 45 by decide] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 44) h
  have htest : ∀ n : Fin 46, n.val ∣ 45 → n.val ≡ 1 [MOD 11] → n.val = 1 ∨ n.val = 45 := by
    decide +kernel
  have hn : Nat.card (Sylow 11 C) = 1 ∨ Nat.card (Sylow 11 C) = 45 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 11 C)
  have hc : Nat.card C = 44 := by
    rcases hn with h | h
    · rwa [h, one_mul] at hi
    · rw [h] at hi
      exact (order1980_involution_centralizer_ne_top hG t ht
        (C.eq_top_of_card_eq (hi.trans hG.symm))).elim
  have hj := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (S : Sylow 11 G) => x ∈ normalizer (S : Set G)) order1980_normalizer_move t P
  rw [order1980_card_conjugate_involutions t ht hconj, hnorm P, hc, hstabilizer] at hj
  let : Fintype (Sylow 11 G) := Fintype.ofFinite _
  let f := MulAction.toPermHom G (Sylow 11 G)
  let s := Perm.sign.comp f
  have hs : s.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal s.ker with hb | htop
    · have hd' := card_dvd_of_injective s ((MonoidHom.ker_eq_bot_iff s).mp hb)
      rw [hG, Nat.card_eq_fintype_card, Fintype.card_units_int] at hd'
      exact ((by decide : ¬ 1980 ∣ 2) hd').elim
    · exact htop
  have hker : t ∈ s.ker := by rw [hs]; exact Subgroup.mem_top t
  have heven : Perm.sign (f t) = 1 := MonoidHom.mem_ker.mp hker
  have hpow : f t ^ 2 = 1 := by
    rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have hsize : Fintype.card (Sylow 11 G) = 45 := Nat.card_eq_fintype_card.symm.trans hS
  have hfix : Fintype.card (Function.fixedPoints (f t)) = 23 := by
    rw [← Nat.card_eq_fintype_card]
    let e : Function.fixedPoints (f t) ≃ {S : Sylow 11 G // t ∈ normalizer (S : Set G)} :=
      (Equiv.refl (Sylow 11 G)).subtypeEquiv fun S =>
        (show f t S = S ↔ t ∈ normalizer (S : Set G) from Sylow.smul_eq_iff_mem_normalizer)
    exact (Nat.card_congr e).trans (by omega)
  have hodd : Perm.sign (f t) = -1 := by
    rw [Perm.sign_of_pow_two_eq_one hpow, hsize, hfix]
    decide +kernel
  exact (by decide : (-1 : ℤˣ) ≠ 1) (hodd.symm.trans heven)

end Erdos1160

/-- info: 'Erdos1160.order1980_simple_false_of_involution_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1980_simple_false_of_involution_counts
