module

public import Erdos1160.Order1680SimpleNormalizers

import all Erdos1160.Order1040InvolutionIncidence
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.ConjugacyActionIncidence

/-!
# Involutions in Sylow seven normalizers at order 1680

The seven inverting involutions in one normalizer lie in a single
conjugacy class. Its size follows from the number of Sylow seven
subgroups fixed by an involution in that class.
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] [Fact (Nat.Prime 7)]

/-- A simple group of order 1680 with 120 Sylow seven subgroups would
have at least seventy involutions. -/
theorem order1680_involutions_lower_bound (hG : Nat.card G = 1680)
    (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120) :
    70 ≤ Nat.card {x : G // orderOf x = 2} := by
  classical
  let P : Sylow 7 G := default
  let M := normalizer (P : Set G)
  obtain ⟨hM, hC⟩ := order1680_sylow_seven_centralizer hG hns h7 P
  change Nat.card M = 14 at hM
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [hM]; decide)
  let t : G := u
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u).trans hu
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have htM : t ∈ M := u.property
  have htC : t ∉ centralizer (P : Set G) := by
    intro h
    have hd := (centralizer (P : Set G)).orderOf_dvd_natCard h
    rw [ht, hC] at hd
    exact (by decide : ¬ 2 ∣ 7) hd
  have htI := (involution_centralizes_or_inverts_prime_subgroup (P : Subgroup G) hP hsq htM).resolve_left htC
  let A : Set G := {x | IsConj t x ∧ x ∈ M}
  let C := centralizer ({t} : Set G)
  have hf (a : P) : a.val * t * a.val⁻¹ = a.val ^ 2 * t := by
    have h := mul_inv_eq_iff_eq_mul.mp (htI a.val⁻¹ (inv_mem a.property))
    rw [inv_inv] at h
    rw [mul_assoc, h, ← mul_assoc, ← pow_two]
  let f (a : P) : A := ⟨a.val * t * a.val⁻¹,
    isConj_iff.mpr ⟨a.val, rfl⟩,
    M.mul_mem (M.mul_mem (le_normalizer a.property) htM) (M.inv_mem (le_normalizer a.property))⟩
  have hfinj : Function.Injective f := by
    intro a b h
    have h' : a.val * t * a.val⁻¹ = b.val * t * b.val⁻¹ := congrArg Subtype.val h
    rw [hf, hf] at h'
    exact (P.isPGroup'.powEquiv' (show ¬ 7 ∣ 2 by decide)).injective
      (Subtype.ext (mul_right_cancel h'))
  have hA7 : 7 ≤ Nat.card A := hP ▸ Nat.card_le_card_of_injective f hfinj
  have hDis : Disjoint A (P : Set G) := Set.disjoint_left.mpr (fun x hx hxP => by
    have hd := (P : Subgroup G).orderOf_dvd_natCard hxP
    rw [order1040_conj_orderOf hx.1, ht, hP] at hd
    exact (by decide : ¬ 2 ∣ 7) hd)
  have hsub : A ∪ (P : Set G) ⊆ (M : Set G) := by
    rintro x (hx | hx)
    · exact hx.2
    · exact le_normalizer hx
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hDis, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq] at hle
  change Nat.card A + Nat.card P ≤ Nat.card M at hle
  rw [hP, hM] at hle
  have hA : Nat.card A = 7 := by omega
  let X := Sylow 7 G
  let F := fixedBy X t
  have hFpos : 0 < Nat.card F := by
    let : Nonempty F := ⟨P, Sylow.smul_eq_iff_mem_normalizer.mpr htM⟩
    exact Nat.card_pos
  have hFle : Nat.card F ≤ 18 := by
    have h := card_fixedBy_sylow_le_of_inverts P hP (by decide) htI
    rw [h7] at h
    exact h
  let : Fintype X := Fintype.ofFinite _
  let v := MulAction.toPermHom G X
  have hsign := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) v t
  have hsqv : v t ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  have hFmod : Nat.card F ≡ 0 [MOD 4] := by
    have h : Nat.card F ≡ Nat.card X [MOD 4] := by
      change Nat.card (Function.fixedPoints (v t)) ≡ Nat.card X [MOD 4]
      simpa only [Nat.card_eq_fintype_card] using card_fixedPoints_modEq_four_of_sign_eq_one (v t) hsqv hsign
    rw [show Nat.card X = 120 from h7] at h
    exact h.trans (by decide)
  have hinc := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (Q : Sylow 7 G) => x ∈ normalizer (Q : Set G)) order1040_normalizer_move t P
  have hfix : {Q : Sylow 7 G | t ∈ normalizer (Q : Set G)} = F :=
    Set.ext fun _ => Sylow.smul_eq_iff_mem_normalizer.symm
  change Nat.card A * Nat.card C =
    Nat.card {Q : Sylow 7 G | t ∈ normalizer (Q : Set G)} * Nat.card (stabilizer G P) at hinc
  rw [hfix, P.stabilizer_eq_normalizer, show Nat.card (normalizer (P : Set G)) = 14 from hM, hA] at hinc
  have hCf : Nat.card C = 2 * Nat.card F := by omega
  have hCd : Nat.card C ∣ 1680 := hG ▸ C.card_subgroup_dvd_card
  have hF16 : Nat.card F ≠ 16 := by
    intro h
    rw [hCf, h] at hCd
    exact (by decide : ¬ 2 * 16 ∣ 1680) hCd
  have hC24 : Nat.card C ≤ 24 := by
    change Nat.card F % 4 = 0 at hFmod
    omega
  have hprod : Nat.card C * C.index = 1680 := C.card_mul_index.trans hG
  have hmul := Nat.mul_le_mul_right C.index hC24
  rw [hprod] at hmul
  have hindex : 70 ≤ C.index := by omega
  change 70 ≤ (centralizer ({t} : Set G)).index at hindex
  rw [Subgroup.index_centralizer_eq_ncard] at hindex
  change 70 ≤ ({x : G | orderOf x = 2} : Set G).ncard
  exact hindex.trans (Set.ncard_le_ncard (fun _ hx => (order1040_conj_orderOf hx).trans ht))

end Erdos1160

/-- info: 'Erdos1160.order1680_involutions_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1680_involutions_lower_bound
