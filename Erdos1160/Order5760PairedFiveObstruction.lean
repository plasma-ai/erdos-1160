module

public import Erdos1160.PairedPrimeClassProducts
public import Erdos1160.CyclicSylowInverseFusion
public import Erdos1160.SylowCore

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem conjugate_order {G : Type*} [Group G] {u v : G} (h : IsConj u v) :
    orderOf u = orderOf v := by
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  exact ((MulAut.conj k).orderOf_eq u).symm.trans (congrArg orderOf hk)

private theorem class_product_double_le {G : Type*} [Group G] [Fintype G] (t z : G)
    (ht : orderOf t = 2) (hd : ¬ IsConj z (z ^ 2))
    (hz : MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk z) ≠ 0) :
    Nat.card (ConjClasses.mk z).carrier + Nat.card (ConjClasses.mk (z ^ 2)).carrier ≤
      Nat.card (ConjClasses.mk t).carrier ^ 2 := by
  classical
  let C := ConjClasses.mk t
  let f (w : C.carrier × C.carrier) := w.1.val * w.2.val
  have hcon (u v : G) (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) :
      (ConjClasses.mk (u * v)).carrier ⊆ Set.range f := by
    intro g hg
    obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hg)).symm
    refine ⟨(⟨_, (C.conj_mem_carrier_iff a u).mpr hu⟩, ⟨_, (C.conj_mem_carrier_iff a v).mpr hv⟩), ?_⟩
    change a * u * a⁻¹ * (a * v * a⁻¹) = g
    rw [← ha]
    group
  rw [MonoidAlgebra.classMulCoeff_eq (z := z) ConjClasses.mem_carrier_mk] at hz
  obtain ⟨⟨⟨u, v⟩, hu, hv, he⟩⟩ := (Nat.card_ne_zero.mp hz).1
  change u * v = z at he
  have hv2 : v⁻¹ = v := by
    have ho := conjugate_order (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hv))
    have hpow : v * v = 1 := by rw [← pow_two, ← ht, ← ho, pow_orderOf_eq_one]
    exact (eq_inv_of_mul_eq_one_left hpow).symm
  have hsq : u * (v * u * v⁻¹) = z ^ 2 := by rw [hv2, ← he, pow_two]; group
  have hsub₁ := hcon u v hu hv
  have hsub₂ := hcon u (v * u * v⁻¹) hu ((C.conj_mem_carrier_iff v u).mpr hu)
  rw [he] at hsub₁
  rw [hsq] at hsub₂
  have hdis : Disjoint (ConjClasses.mk z).carrier (ConjClasses.mk (z ^ 2)).carrier := by
    rw [Set.disjoint_left]
    intro g h₁ h₂
    exact hd (ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp h₁).symm.trans (ConjClasses.mem_carrier_iff_mk_eq.mp h₂)))
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _)]
  refine (Set.ncard_le_ncard (Set.union_subset hsub₁ hsub₂) (Set.finite_range f)).trans ?_
  have h := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))
  simpa only [Nat.card_coe_set_eq, Nat.card_prod, pow_two] using h

set_option maxHeartbeats 1000000 in
theorem false_of_simple_order5760_five_hundred_seventy_six_fives {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 5760) (hn : Nat.card (Sylow 5 G) = 576) : False := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hp : Nat.Prime (Nat.card G) := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 5760)
    omega
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1152) hG (by decide)).1
  have hN := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hn, hG] at hN
  obtain ⟨x, hx, hcent, hfusion⟩ := exists_generator_with_inverse_sylow_fusion hns P hP (by omega)
  let U : Sylow 2 G := default
  have hU : Nat.card U = 128 := (sylow_card_index_of_card_eq_prime_pow_mul U (a := 7) (k := 45) hG (by decide)).1
  let : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by rw [hU]; decide)
  have htwo : 2 ∣ Nat.card (center U) := (U.isPGroup'.to_subgroup (center U)).card_eq_or_dvd.resolve_left
    (fun h => (U.isPGroup'.bot_lt_center.ne' ((center U).eq_bot_of_card_eq h)))
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := center U) 2 htwo
  let t : G := w.val.val
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe w.val).trans ((Subgroup.orderOf_coe w).trans hw)
  have hUC : U.toSubgroup ≤ centralizer ({t} : Set G) := by
    intro g hg
    exact mem_centralizer_singleton_iff.mpr
      (congrArg (fun y : U => y.val) (Subgroup.mem_center_iff.mp w.property (⟨g, hg⟩ : U)))
  have h128 : 128 ≤ Nat.card (centralizer ({t} : Set G)) := hU ▸ Subgroup.card_le_of_le hUC
  have ht45 : Nat.card (ConjClasses.mk t).carrier ≤ 45 := by
    have h := ConjClasses.nat_card_carrier_mul_card_centralizer t
    rw [hG] at h
    have hh := Nat.mul_le_mul_left (Nat.card (ConjClasses.mk t).carrier) h128
    rw [h] at hh
    omega
  have htne : t ≠ 1 := fun he => by simp [he] at ht
  have hdis (a : ZMod 5) (_ : a ≠ 0) : ¬ IsConj t (x ^ a.val) := by
    intro hc
    have hh := orderOf_pow_dvd (x := x) a.val
    rw [← conjugate_order hc, ht, hx] at hh
    exact (by decide : ¬ 2 ∣ 5) hh
  obtain ⟨a, ha, hpos⟩ := exists_product_on_paired_five_column x hx hcent hfusion t htne hdis
  let b : ZMod 5 := 2 * a
  have hb : b ≠ 0 := mul_ne_zero (by decide) ha
  have he : (x ^ a.val) ^ 2 = x ^ b.val := by
    rw [← pow_mul, pow_eq_pow_iff_modEq, hx]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat, b, mul_comm]
  have hh : ¬ IsConj (x ^ a.val) ((x ^ a.val) ^ 2) := by
    rw [he, hfusion a b ha hb]
    have hc : ∀ u : ZMod 5, u ≠ 0 → ¬ (2 * u = u ∨ 2 * u = -u) := by decide
    exact hc a ha
  have hbound := class_product_double_le t (x ^ a.val) ht hh hpos
  rw [he] at hbound
  have hsize (u : ZMod 5) (hu : u ≠ 0) : Nat.card (ConjClasses.mk (x ^ u.val)).carrier = 1152 := by
    have h := ConjClasses.nat_card_carrier_mul_card_centralizer (x ^ u.val)
    rw [hcent u hu, hG] at h
    omega
  rw [hsize a ha, hsize b hb] at hbound
  have := Nat.pow_le_pow_left ht45 2
  omega

end Erdos1160
