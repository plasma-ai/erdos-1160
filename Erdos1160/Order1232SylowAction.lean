module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.Order1232Normalizer
import Erdos1160.SylowCore

/-!
# Sylow seven actions at orders 616 and 1232
-/

@[expose] public section

open CategoryTheory Equiv Subgroup

namespace Erdos1160

private theorem normal_eleven_of_kernel_eleven_or_twenty_two {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 11 ∨ Nat.card K = 22) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 K := default
  have hP : Nat.card P = 11 ∧ P.index ∣ 2 := by
    rcases hK with h | h
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1)
        h (by decide)
      exact ⟨hcard, hidx ▸ one_dvd 2⟩
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2)
        h (by decide)
      exact ⟨hcard, hidx ▸ dvd_rfl⟩
  have hd : Nat.card (Sylow 11 K) ∣ 2 := P.card_dvd_index.trans hP.2
  have hmod := card_sylow_modEq_one 11 K
  change Nat.card (Sylow 11 K) % 11 = 1 at hmod
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  let : Subsingleton (Sylow 11 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]

private theorem card_stabilizer_mul_card_sylow (P : Sylow 7 G) :
    Nat.card (normalizer (P : Set G)) * Nat.card (Sylow 7 G) = Nat.card G := by
  rw [P.card_eq_index_normalizer, Subgroup.card_mul_index]

omit [Finite G] [Fact (Nat.Prime 7)] in
private theorem sylow_seven_action_ker_le_normalizer (P : Sylow 7 G) :
    (MulAction.toPermHom G (Sylow 7 G)).ker ≤ normalizer (P : Set G) := by
  intro x hx
  apply Sylow.smul_eq_iff_mem_normalizer.mp
  exact congrArg (fun u : Perm (Sylow 7 G) => u P) (MonoidHom.mem_ker.mp hx)

/-- Eight Sylow seven subgroups force a normal subgroup of order eleven. -/
theorem normal_eleven_of_eight_sylow_seven
    (hG : Nat.card G = 616 ∨ Nat.card G = 1232)
    (hP : ∀ P : Sylow 7 G, Nat.card P = 7) (h8 : Nat.card (Sylow 7 G) = 8) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 11 := by
  let X := Sylow 7 G
  let f := MulAction.toPermHom G X
  let P : Sylow 7 G := default
  let H := normalizer (P : Set G)
  have hH : Nat.card H ∣ 154 := by
    have he := card_stabilizer_mul_card_sylow P
    rw [h8] at he
    change Nat.card H * 8 = Nat.card G at he
    rcases hG with h | h
    · have h77 : Nat.card H = 77 := by omega
      rw [h77]
      decide
    · have h154 : Nat.card H = 154 := by omega
      rw [h154]
  have hK₁₅₄ : Nat.card f.ker ∣ 154 :=
    (Subgroup.card_dvd_of_le (sylow_seven_action_ker_le_normalizer P)).trans hH
  have hnot : ¬ 7 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [h8]; decide)
  have hcop : (Nat.card f.ker).Coprime 7 :=
    ((Nat.prime_seven.coprime_iff_not_dvd).mpr hnot).symm
  have hK₂₂ : Nat.card f.ker ∣ 22 := hcop.dvd_of_dvd_mul_left hK₁₅₄
  have hR : Nat.card f.range ∣ (8 : ℕ).factorial := by
    have hd := f.range.card_subgroup_dvd_card
    change Nat.card f.range ∣ Nat.card (Perm (Sylow 7 G)) at hd
    rwa [Nat.card_perm, h8] at hd
  have h11 : 11 ∣ Nat.card G := by rcases hG with h | h <;> rw [h] <;> decide
  rw [← Subgroup.card_ker_mul_card_range f] at h11
  have h11K : 11 ∣ Nat.card f.ker := ((by decide : Nat.Prime 11).dvd_mul.mp h11).resolve_right
    (fun hd => (by decide : ¬ 11 ∣ (8 : ℕ).factorial) (hd.trans hR))
  have htest : ∀ d : Fin 23, (d : ℕ) ∣ 22 → 11 ∣ (d : ℕ) →
      (d : ℕ) = 11 ∨ (d : ℕ) = 22 := by decide +kernel
  have hK := htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK₂₂)⟩ hK₂₂ h11K
  exact normal_eleven_of_kernel_eleven_or_twenty_two f.ker hK

/-- The action on twenty-two Sylow seven subgroups has a kernel of order two, four, or eight. -/
theorem order1232_binary_kernel_of_twenty_two_sylow_seven (hG : Nat.card G = 1232)
    (hP : ∀ P : Sylow 7 G, Nat.card P = 7) (h22 : Nat.card (Sylow 7 G) = 22) :
    ∃ K : Subgroup G, K.Normal ∧ (Nat.card K = 2 ∨ Nat.card K = 4 ∨ Nat.card K = 8) := by
  classical
  let P : Sylow 7 G := default
  let X := Sylow 7 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  let S := H.map f
  have hH : Nat.card H = 56 := by
    have h := card_stabilizer_mul_card_sylow P
    rw [h22] at h
    change Nat.card H * 22 = Nat.card G at h
    omega
  have hKH : f.ker ≤ H := sylow_seven_action_ker_le_normalizer P
  have hnot : ¬ 7 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [h22]; decide)
  have hprod : Nat.card f.ker * Nat.card S = Nat.card H := by
    have hh := card_ker_mul_card_range (f.comp H.subtype)
    rw [MonoidHom.range_comp, range_subtype] at hh
    change Nat.card (f.ker.subgroupOf H) * Nat.card S = Nat.card H at hh
    rwa [Nat.card_congr (subgroupOfEquivOfLe hKH).toEquiv] at hh
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP P])
  have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP P]
  have hfz : f z ≠ 1 := by
    intro he
    let u : f.ker := ⟨z, MonoidHom.mem_ker.mpr he⟩
    have hu : orderOf u = 7 := (Subgroup.orderOf_coe u).symm.trans hz'
    exact hnot (hu ▸ orderOf_dvd_natCard u)
  have hfz' : orderOf (f z) = 7 := orderOf_eq_prime
    (by rw [← map_pow, orderOf_dvd_iff_pow_eq_one.mp hz'.dvd, map_one]) hfz
  let C := (P : Subgroup G).map f
  have hC : C = zpowers (f z) := by
    exact (congrArg (Subgroup.map f) hzP.symm).trans (MonoidHom.map_zpowers f _)
  have hSle : S ≤ normalizer (C : Set (Perm X)) := Subgroup.le_normalizer_map f
  have hX : Fintype.card X = 22 := Nat.card_eq_fintype_card.symm.trans h22
  have hfix : Function.fixedPoints (f z) = {P} := by
    ext Q
    change (z : G) • Q = Q ↔ Q = P
    constructor
    · intro h
      have hle : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hzP]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
      have he := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at he
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (he.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hfixcard : Nat.card (Function.fixedPoints (f z)) = 1 := by rw [hfix]; simp
  have hsupport := support_card_twenty_one_of_card_fixedPoints_one hX (f z) hfixcard
  have hS : Nat.card S ∣ 12348 := (Subgroup.card_dvd_of_le hSle).trans
    (card_normalizer_three_seven_cycles_dvd hX C (f z) hC hfz' hsupport)
  have hcop : (Nat.card f.ker).Coprime 7 :=
    ((Nat.prime_seven.coprime_iff_not_dvd).mpr hnot).symm
  have hd56 : Nat.card f.ker ∣ 56 := hH ▸ Subgroup.card_dvd_of_le hKH
  have hK₈ : Nat.card f.ker ∣ 8 := hcop.dvd_of_dvd_mul_left hd56
  have hKne : Nat.card f.ker ≠ 1 := by
    intro he
    rw [he, one_mul, hH] at hprod
    exact (by decide : ¬ 56 ∣ 12348) (hprod ▸ hS)
  have htest : ∀ d : Fin 9, (d : ℕ) ∣ 8 → (d : ℕ) ≠ 1 →
      (d : ℕ) = 2 ∨ (d : ℕ) = 4 ∨ (d : ℕ) = 8 := by decide +kernel
  exact ⟨f.ker, inferInstance,
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK₈)⟩ hK₈ hKne⟩

end Erdos1160

/-- info: 'Erdos1160.normal_eleven_of_eight_sylow_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_eleven_of_eight_sylow_seven

/-- info: 'Erdos1160.order1232_binary_kernel_of_twenty_two_sylow_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1232_binary_kernel_of_twenty_two_sylow_seven
