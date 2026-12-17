module

public import Erdos1160.NormalNilpotentPrime
public import Erdos1160.SylowCore
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Ring

/-! # Abelian subgroups in a group with trivial normal binary core -/

public section

open Finset Subgroup

namespace Erdos1160

private abbrev C {G : Type*} [Group G] (H : Subgroup G) := centralizer (H : Set G)
private noncomputable def measure {G : Type*} [Group G] (H : Subgroup G) := Nat.card H * Nat.card (C H)

private theorem card_prod_le_inf_sup {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card (H ⊓ K : Subgroup G) * Nat.card (H ⊔ K : Subgroup G) := by
  have hne : H.relIndex (H ⊔ K) ≠ 0 := by
    intro h
    have hzero := H.relIndex_mul_card (H ⊔ K)
    rw [h,zero_mul] at hzero
    exact Nat.card_pos.ne' hzero.symm
  have h := Subgroup.relIndex_le_of_le_right (H := H) (show K ≤ H ⊔ K from le_sup_right)
    hne
  have he := H.relIndex_mul_card (H ⊔ K)
  rw [inf_eq_left.mpr le_sup_left] at he
  calc
    Nat.card H * Nat.card K = Nat.card (H ⊓ K : Subgroup G) * (H.relIndex K * Nat.card H) := by
      rw [← H.relIndex_mul_card K]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans_eq he)

private theorem measure_inf_sup {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    measure H * measure K ≤ measure (H ⊓ K) * measure (H ⊔ K) := by
  have h1 : C H ⊓ C K ≤ C (H ⊔ K) := by
    apply le_centralizer_iff.mpr
    exact sup_le (le_centralizer_iff.mp inf_le_left) (le_centralizer_iff.mp inf_le_right)
  have h2 : C H ⊔ C K ≤ C (H ⊓ K) :=
    sup_le (centralizer_le (show (H ⊓ K : Subgroup G) ≤ H from inf_le_left))
      (centralizer_le (show (H ⊓ K : Subgroup G) ≤ K from inf_le_right))
  have hC := (card_prod_le_inf_sup (C H) (C K)).trans
    (Nat.mul_le_mul (Subgroup.card_le_of_le h1) (Subgroup.card_le_of_le h2))
  simpa only [measure,mul_left_comm,mul_assoc,mul_comm] using Nat.mul_le_mul (card_prod_le_inf_sup H K) hC

/-- A characteristic abelian subgroup attains the largest product of a subgroup order
and its centralizer order. -/
theorem exists_characteristic_abelian_maximal_measure (G : Type*) [Group G] [Finite G] :
    ∃ N : Subgroup G, N.Characteristic ∧ IsMulCommutative N ∧
      ∀ H : Subgroup G, Nat.card H * Nat.card (centralizer (H : Set G)) ≤
        Nat.card N * Nat.card (centralizer (N : Set G)) := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  obtain ⟨H,_,hH⟩ := Finset.exists_max_image (univ : Finset (Subgroup G)) measure univ_nonempty
  let S := (univ : Finset (Subgroup G)).filter (fun K => measure K = measure H)
  have hHmem : H ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨N,hN,hmin⟩ := Finset.exists_min_image S (fun K : Subgroup G => Nat.card K) ⟨H,hHmem⟩
  have hval := (mem_filter.mp hN).2
  have hmax (K : Subgroup G) : measure K ≤ measure N := (hH K (mem_univ _)).trans_eq hval.symm
  have hpos : 0 < measure N := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hle (K : Subgroup G) (hK : measure N ≤ measure K) : N ≤ K := by
    have h := (Nat.mul_le_mul_left (measure N) hK).trans (measure_inf_sup N K)
    have hi : measure N ≤ measure (N ⊓ K) := Nat.le_of_mul_le_mul_right
      (h.trans (Nat.mul_le_mul_left _ (hmax (N ⊔ K)))) hpos
    have hmem : N ⊓ K ∈ S := mem_filter.mpr ⟨mem_univ _,(le_antisymm (hmax _) hi).trans hval⟩
    exact (Subgroup.eq_of_le_of_card_ge inf_le_left (hmin _ hmem)).symm.le.trans inf_le_right
  have hc : IsMulCommutative N := by
    apply le_centralizer_iff_isMulCommutative.mp (hle (C N) ?_)
    have hcc : N ≤ C (C N) := le_centralizer_iff.mp (show C N ≤ C N from le_rfl)
    simpa only [measure,mul_comm] using Nat.mul_le_mul_right (Nat.card (C N)) (Subgroup.card_le_of_le hcc)
  have hchar : N.Characteristic := by
    apply Subgroup.characteristic_iff_map_le.mpr
    intro e
    have hC := Subgroup.map_centralizer_le_centralizer_image (N : Set G) e.toMonoidHom
    have hcard : Nat.card (C N) ≤ Nat.card (C (N.map e.toMonoidHom)) := by
      change _ ≤ Nat.card (centralizer (e.toMonoidHom '' (N : Set G)))
      simpa only [Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective] using Subgroup.card_le_of_le hC
    have ht : measure N ≤ measure (N.map e.toMonoidHom) := by
      unfold measure
      rw [Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective]
      exact Nat.mul_le_mul_left _ hcard
    exact (Subgroup.eq_of_le_of_card_ge (hle _ ht) (Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective).le).symm.le
  exact ⟨N,hchar,hc,hmax⟩

/-- An abelian subgroup of a binary Sylow group with index 2^e leaves at most
2e plus twice the number of binary digits of the odd part in the binary exponent. -/
theorem binary_exponent_le_of_abelian_subgroup {G : Type*} [Group G] [Finite G]
    {u e q : ℕ} (hG : Nat.card G = 2^u*q) (hq : Odd q)
    (hcore : ∀ P : Subgroup G, P.Normal → IsPGroup 2 P → P = ⊥)
    (A : Subgroup G) [IsMulCommutative A] (hA : Nat.card A * 2^e = 2^u) :
    2^u ≤ 2^(2*e)*q^2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨N,hchar,hcomm,hmax⟩ := exists_characteristic_abelian_maximal_measure G
  let : N.Characteristic := hchar
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm.is_comm.comm }
  have hn := not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot N hcore
  have hc := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn
  have hd : Nat.card N ∣ q := (hc.symm.pow_right u).dvd_of_dvd_mul_left (hG ▸ N.card_subgroup_dvd_card)
  have hs : Nat.card A * Nat.card A ≤ q*(2^u*q) :=
    ((Nat.mul_le_mul_left _ (Subgroup.card_le_of_le (Subgroup.le_centralizer A))).trans (hmax A)).trans
      (Nat.mul_le_mul (Nat.le_of_dvd hq.pos hd) ((Nat.card_le_card_of_injective _ (C N).subtype_injective).trans_eq hG))
  apply Nat.le_of_mul_le_mul_right (c := 2^u) _ (Nat.two_pow_pos _)
  calc
    2^u*2^u = (Nat.card A*Nat.card A)*(2^e*2^e) := by rw [←hA]; ring
    _ ≤ q*(2^u*q)*(2^e*2^e) := Nat.mul_le_mul_right _ hs
    _ = 2^(2*e)*q^2*2^u := by rw [two_mul e,pow_add]; ring

end Erdos1160

/-- info: 'Erdos1160.binary_exponent_le_of_abelian_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binary_exponent_le_of_abelian_subgroup
