module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The Sylow eleven action at order 792

Twelve Sylow eleven subgroups give a permutation action whose stabilizer
image has order dividing 110. The action kernel then has a characteristic
subgroup of order three.
-/

@[expose] public section

open CategoryTheory Equiv Subgroup

namespace Erdos1160

/-- On one more point than its order, a prime-order permutation subgroup
has normalizer order dividing the order of the cyclic holomorph. -/
theorem card_normalizer_prime_perm_succ_dvd {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : p.Prime) (hX : Fintype.card X = p + 1) (C : Subgroup (Perm X))
    (hC : Nat.card C = p) :
    Nat.card (normalizer (C : Set (Perm X))) ∣ p * (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Perm X) = p := (Subgroup.orderOf_coe x).trans hx
  have hcycle : (x : Perm X).IsCycle :=
    Perm.isCycle_of_prime_order' (hx'.symm ▸ hp) (by rw [hX, hx']; have := hp.two_le; omega)
  have htype : (x : Perm X).cycleType = {p} := by
    rw [hcycle.cycleType, ← hcycle.orderOf, hx']
  have hcentralizer : Nat.card (centralizer ({(x : Perm X)} : Set (Perm X))) = p := by
    rw [Perm.nat_card_centralizer, htype, hX]
    simp
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ∣ p := by
    change Nat.card C.normalizerMonoidHom.ker ∣ p
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set (Perm X)))).toEquiv]
    exact hcentralizer ▸ Subgroup.card_dvd_of_le
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.property))
  have hAut : Nat.card (MulAut C) = p - 1 := by
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime hp]
  have hrange : Nat.card f.range ∣ p - 1 := hAut ▸ f.range.card_subgroup_dvd_card
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_dvd_mul hker hrange

/-- Every group of order 792 has a normal subgroup of order eleven or three. -/
theorem order792_normal_eleven_or_three (G : FiniteGrp.{0}) (hG : Nat.card G = 792) :
    HasNormalPrime 11 G ∨ HasNormalThree G := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 72 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 72) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 72 := (hP P).2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 11 G
  have hcases (d : Fin 73) : (d : ℕ) ∣ 72 → (d : ℕ) ≡ 1 [MOD 11] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 12 := by
    revert d
    decide +kernel
  rcases hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm with h | h
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  change Nat.card (Sylow 11 G) = 12 at h
  let X := Sylow 11 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  let S := H.map f
  have hX : Fintype.card X = 12 := Nat.card_eq_fintype_card.symm.trans h
  have hH : Nat.card H = 66 := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, h, hG] at hh
    omega
  have hKH : f.ker ≤ H := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm X => v P) (MonoidHom.mem_ker.mp hx)
  have hnot : ¬ 11 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [h]; decide)
  have hk66 : Nat.card f.ker ∣ 66 := hH ▸ card_dvd_of_le hKH
  have hk : Nat.card f.ker ∣ 6 :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hnot |>.symm.dvd_of_dvd_mul_left
      (show Nat.card f.ker ∣ 11 * 6 from hk66)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (by rw [(hP P).1])
  have hz' : orderOf (z : G) = 11 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', (hP P).1]
  have hfz : f z ≠ 1 := by
    intro he
    let u : f.ker := ⟨z, MonoidHom.mem_ker.mpr he⟩
    have hu : orderOf u = 11 := (Subgroup.orderOf_coe u).symm.trans hz'
    exact hnot (hu ▸ orderOf_dvd_natCard u)
  have hzpow : (f z) ^ 11 = 1 := by
    rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hz'.dvd, map_one]
  have hfz' : orderOf (f z) = 11 := orderOf_eq_prime hzpow hfz
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 11 := by
    change Nat.card ((P : Subgroup G).map f) = 11
    rw [← hzP, MonoidHom.map_zpowers, Nat.card_zpowers, hfz']
  have hSle : S ≤ normalizer (C : Set (Perm X)) := Subgroup.le_normalizer_map f
  have hSd : Nat.card S ∣ 110 :=
    (Subgroup.card_dvd_of_le hSle).trans (card_normalizer_prime_perm_succ_dvd
      (by decide : Nat.Prime 11) hX C hC)
  have hprod : Nat.card f.ker * Nat.card S = 66 := by
    have hh := card_ker_mul_card_range (f.comp H.subtype)
    rw [MonoidHom.range_comp, range_subtype] at hh
    change Nat.card (f.ker.subgroupOf H) * Nat.card S = Nat.card H at hh
    rw [Nat.card_congr (subgroupOfEquivOfLe hKH).toEquiv, hH] at hh
    exact hh
  have h3prod : 3 ∣ Nat.card f.ker * Nat.card S := by rw [hprod]; decide
  have h3k : 3 ∣ Nat.card f.ker := (Nat.prime_three.dvd_mul.mp h3prod).resolve_right
    (fun h3 => (by decide : ¬ 3 ∣ 110) (h3.trans hSd))
  have hKcases (d : Fin 7) : (d : ℕ) ∣ 6 → 3 ∣ (d : ℕ) → (d : ℕ) = 3 ∨ (d : ℕ) = 6 := by
    revert d
    decide +kernel
  have hK := hKcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk)⟩ hk h3k
  let T : Sylow 3 f.ker := default
  have hT : Nat.card T = 3 ∧ (T.index = 1 ∨ T.index = 2) := by
    rcases hK with h | h
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 1)
        (by simpa using h) (by decide)
      exact ⟨hcard, Or.inl hidx⟩
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 2)
        (by simpa using h) (by decide)
      exact ⟨hcard, Or.inr hidx⟩
  have htn : (T : Subgroup f.ker).Normal := by
    rcases hT.2 with h | h
    · exact Subgroup.normal_of_index_eq_one h
    · exact Subgroup.normal_of_index_eq_two h
  let : (T : Subgroup f.ker).Characteristic := T.characteristic_of_normal htn
  exact Or.inr ⟨(T : Subgroup f.ker).map f.ker.subtype, inferInstance,
    (Subgroup.card_map_of_injective f.ker.subtype_injective).trans hT.1⟩

end Erdos1160

/--
info: 'Erdos1160.card_normalizer_prime_perm_succ_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_normalizer_prime_perm_succ_dvd

/-- info: 'Erdos1160.order792_normal_eleven_or_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order792_normal_eleven_or_three
