module

public import Erdos1160.SimpleSylowAutomorphismOrder
public import Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order3300RadicalQuotients
import all Erdos1160.Order3960RadicalQuotients
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

@[expose] public section

open Equiv Subgroup MulAction
open scoped Pointwise

namespace Erdos1160

private theorem card_normalizer_of_repeated_prime_cycles_dvd {X : Type*} [Fintype X] [DecidableEq X]
    {p k : ℕ} [Fact p.Prime] (s : Perm X) (hs : orderOf s = p) (hk : 0 < k)
    (hc : Fintype.card X = k * p + 1) (hfix : Nat.card (Function.fixedPoints s) = 1) :
    Nat.card (normalizer (zpowers s : Set (Perm X))) ∣ p ^ k * k.factorial * (p - 1) := by
  classical
  let C := zpowers s
  let N := normalizer (C : Set (Perm X))
  have hC : Nat.card C = p := (Nat.card_zpowers s).trans hs
  have hp : p.Prime := Fact.out
  have ht := Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hsum := s.sum_cycleType_le
  rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, hc] at hfix
  rw [hc] at hsum
  have hm : s.cycleType.sum = k * p := by omega
  have hsize : s.cycleType.card = k := by
    have he := hm
    rw [ht, Multiset.sum_replicate, nsmul_eq_mul] at he
    exact Nat.eq_of_mul_eq_mul_right hp.pos he
  have htype : s.cycleType = Multiset.replicate k p := by simpa only [hsize] using ht
  have hset : (Multiset.replicate k p).toFinset = {p} := by
    ext x
    simp [show k ≠ 0 by omega]
  have hcent : Nat.card (centralizer ({s} : Set (Perm X))) = p ^ k * k.factorial := by
    rw [Perm.nat_card_centralizer, hc, hm, htype, hset, Finset.prod_singleton,
      Multiset.prod_replicate, Multiset.count_replicate_self]
    simp
  let g := C.normalizerMonoidHom
  have hker : Nat.card g.ker = p ^ k * k.factorial := by
    change Nat.card C.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Perm X)))).toEquiv]
    change Nat.card (centralizer ((zpowers s : Subgroup (Perm X)) : Set (Perm X))) = _
    rw [zpowers_eq_closure, centralizer_closure, hcent]
  have haut : Nat.card (MulAut C) = p - 1 := by
    let : IsCyclic C := isCyclic_of_prime_card hC
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime hp]
  change Nat.card N ∣ _
  have hN : Nat.card N ∣ p ^ k * k.factorial * (p - 1) := by
    rw [← Subgroup.card_ker_mul_card_range g, hker]
    exact Nat.mul_dvd_mul_left _ (haut ▸ g.range.card_subgroup_dvd_card)
  exact hN

/-- The nontrivial orbits of a prime-order Sylow subgroup have equal length.
Counting their permutations bounds the automorphisms, including outer automorphisms. -/
theorem card_mulAut_dvd_repeated_prime_sylow {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p k : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p) (hk : 0 < k)
    (hc : Nat.card (Sylow p G) = k * p + 1) :
    Nat.card (MulAut G) ∣ (p ^ k * k.factorial * (p - 1)) * (k * p + 1) := by
  classical
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let H := stabilizer (MulAut G) P
  let f := MulAction.toPermHom G X
  let a := MulAction.toPermHom (MulAut G) X
  have hp : p.Prime := Fact.out
  have hkpos : 0 < k * p := Nat.mul_pos hk hp.pos
  have hf : Function.Injective f := injective_sylow_action_of_simple (by
    rw [hc]; omega)
  have ha : Function.Injective a := mulAut_sylow_action_injective hf
  let C := P.toSubgroup.map f
  have hconj (b : H) {z : Perm X} (hz : z ∈ C) : a b.val * z * (a b.val)⁻¹ ∈ C := by
    obtain ⟨x, hx, rfl⟩ := hz
    have he := congrArg (fun R : X => R.toSubgroup) (mem_stabilizer_iff.mp b.property)
    change b.val • P.toSubgroup = P.toSubgroup at he
    have hx' : b.val x ∈ P.toSubgroup := by
      change b.val • x ∈ P.toSubgroup
      rw [← he]
      exact Subgroup.smul_mem_pointwise_smul x b.val P.toSubgroup hx
    refine ⟨b.val x, hx', ?_⟩
    have hg : MulAut.conj (b.val x) = b.val * MulAut.conj x * b.val⁻¹ := by
      apply MulEquiv.ext
      intro y
      change b.val x * y * (b.val x)⁻¹ = b.val (x * (b.val.symm y) * x⁻¹)
      rw [map_mul, map_mul, map_inv, b.val.apply_symm_apply]
    have heq (y : G) : f y = a (MulAut.conj y) := Equiv.ext fun _ => rfl
    rw [heq, heq, hg, map_mul, map_mul, map_inv]
  have hle : H.map a ≤ normalizer (C : Set (Perm X)) := by
    rintro z ⟨b, hb, rfl⟩
    apply mem_normalizer_iff.mpr
    intro x
    refine ⟨hconj ⟨b, hb⟩, fun hh => ?_⟩
    have h := hconj (⟨b, hb⟩ : H)⁻¹ hh
    simpa only [Subgroup.coe_inv, map_inv, inv_inv, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one] using h
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP])
  have hz' : orderOf (z : G) = p := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = (P : Subgroup G) := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP])
  let s := f z
  have hord : orderOf s = p := (orderOf_injective f hf _).trans hz'
  have hmap : C = zpowers s := (congrArg (Subgroup.map f) hzp.symm).trans (MonoidHom.map_zpowers f _)
  have hfix : Function.fixedPoints s = {P} := by
    ext Q
    change (z : G) • Q = Q ↔ Q = P
    constructor
    · intro he
      have hle : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hzp]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp he)
      have hi := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at hi
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (hi.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hd : Nat.card H ∣ p ^ k * k.factorial * (p - 1) := by
    have hdiv := Subgroup.card_dvd_of_le hle
    rw [Subgroup.card_map_of_injective ha,hmap] at hdiv
    exact hdiv.trans (card_normalizer_of_repeated_prime_cycles_dvd s hord hk
      (Nat.card_eq_fintype_card.symm.trans hc) (by rw [hfix]; simp))
  have ho : orbit (MulAut G) P = Set.univ := Set.eq_univ_of_forall fun R => by
    obtain ⟨g, hg⟩ := exists_smul_eq G P R
    exact ⟨MulAut.conj g, hg⟩
  have hi : H.index = k * p + 1 := by
    change (stabilizer (MulAut G) P).index = _
    rw [index_stabilizer, ho, Set.ncard_univ, hc]
  rw [← H.card_mul_index, hi]
  exact Nat.mul_dvd_mul hd dvd_rfl

end Erdos1160
