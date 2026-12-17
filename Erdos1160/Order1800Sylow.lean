module

public import Erdos1160.Order1800NormalCore

import Erdos1160.Order1800SylowFive
import Erdos1160.OrderNineHundredSylow
import Mathlib.GroupTheory.IndexNormal

/-!
# Normal five subgroups at order 1800

Six Sylow five subgroups supply an index-six subgroup. With thirty-six,
the centralizer of a shared element supplies a normal five subgroup,
either directly or through a subgroup of index two or six.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem exists_normal_five_of_central_sylow_member [Fact (Nat.Prime 5)]
    (P : Sylow 5 G) (hP : Nat.card P = 25) {x : G} (hx : x ≠ 1) (hxP : x ∈ P)
    (hxc : x ∈ Subgroup.center G) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 5 := by
  let a : (P : Subgroup G) := ⟨x, hxP⟩
  have ha : orderOf x ∣ 25 := by
    have h := orderOf_dvd_natCard a
    rw [hP] at h
    exact (Subgroup.orderOf_coe a).symm ▸ h
  have htest : ∀ d : Fin 26, (d : ℕ) ∣ 25 → (d : ℕ) ≠ 1 → 5 ∣ (d : ℕ) := by
    decide +kernel
  let Z := Subgroup.zpowers x
  have hZn : 5 ∣ Nat.card Z := by
    rw [Nat.card_zpowers]
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) ha)⟩ ha
      (fun h => hx (orderOf_eq_one_iff.mp h))
  have hZc : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hxc
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := Z) 5 hZn
  let N := Subgroup.zpowers (y : G)
  have hN : Nat.card N = 5 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe y).trans hy)
  exact ⟨N, Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr (hZc y.property)), hN⟩

/-- Every group of order 1800 has a normal subgroup of order five or twenty-five. -/
theorem order1800_normal_five_or_twenty_five (hG : Nat.card G = 1800) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 5 ∨ Nat.card N = 25) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hcard (P : Sylow 5 G) : Nat.card P = 25 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 72) hG (by decide)).1
  rcases order1800_sylow_five_count_cases hG with h1 | h6 | h36
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    let P : Sylow 5 G := default
    exact ⟨P, P.normal_of_subsingleton, Or.inr (hcard P)⟩
  · let P : Sylow 5 G := default
    exact order1800_normal_five_or_twenty_five_of_index_six hG
      (Subgroup.normalizer (P : Set G)) (P.card_eq_index_normalizer.symm.trans h6)
  obtain ⟨P, Q, x, hPQ, hx, hxP, hxQ⟩ := exists_order1800_sylow_five_overlap hG h36
  let C := Subgroup.centralizer ({x} : Set G)
  rcases order1800_overlap_centralizer_card_cases hG h36 hPQ hxP hxQ with h300 | h900 | h1800
  · have hC : C.index = 6 := by
      have h := C.card_mul_index
      rw [h300, hG] at h
      omega
    exact order1800_normal_five_or_twenty_five_of_index_six hG C hC
  · have hC : C.index = 2 := by
      have h := C.card_mul_index
      rw [h900, hG] at h
      omega
    let : C.Normal := Subgroup.normal_of_index_eq_two hC
    apply order1800_lift_normal_five_or_twenty_five hG C
    rcases order900_normal_five_or_twenty_five h900 with ⟨N, hNn, hN⟩ | ⟨N, hNn, hN⟩
    · exact ⟨N, hNn, Or.inl hN⟩
    · exact ⟨N, hNn, Or.inr hN⟩
  · have hC : C = ⊤ := C.eq_top_of_card_eq (h1800.trans hG.symm)
    have hxc : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro y
      have hy : y ∈ C := by rw [hC]; exact Subgroup.mem_top y
      exact ((Subgroup.mem_centralizer_iff.mp hy) x (Set.mem_singleton x)).symm
    obtain ⟨N, hNn, hN⟩ := exists_normal_five_of_central_sylow_member P (hcard P) hx hxP hxc
    exact ⟨N, hNn, Or.inl hN⟩

end Erdos1160

/-- info: 'Erdos1160.order1800_normal_five_or_twenty_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1800_normal_five_or_twenty_five
