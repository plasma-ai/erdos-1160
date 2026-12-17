module

public import Erdos1160.NormalPrime

import Erdos1160.FourSylowThree
import Erdos1160.Order792Sylow
import Erdos1160.Order840FifteenNormalizer
import Erdos1160.Order840SelfNormalizer
import Erdos1160.Order840SmallKernel
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow seven action at order 840
-/

@[expose] public section

open CategoryTheory Equiv Subgroup

namespace Erdos1160

private theorem has_normal_five_of_kernel_order_five_or_fifteen {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 5 ∨ Nat.card K = 15) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 K := default
  have hP : Nat.card P = 5 ∧ (P.index = 1 ∨ P.index = 3) := by
    rcases hK with h | h
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1)
        (by simpa using h) (by decide)
      exact ⟨hcard, Or.inl hidx⟩
    · obtain ⟨hcard, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 3)
        (by simpa using h) (by decide)
      exact ⟨hcard, Or.inr hidx⟩
  have hcd : Nat.card (Sylow 5 K) ∣ 3 := P.card_dvd_index.trans (by
    rcases hP.2 with h | h
    · exact h.symm ▸ one_dvd 3
    · exact h.symm ▸ dvd_rfl)
  have hmod := card_sylow_modEq_one 5 K
  change Nat.card (Sylow 5 K) % 5 = 1 at hmod
  have hc := Nat.le_of_dvd (by decide : 0 < 3) hcd
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : (P : Subgroup K).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

private theorem order840_short_sylow_action (G : FiniteGrp.{0}) (hG : Nat.card G = 840)
    (hcount : Nat.card (Sylow 7 G) = 8 ∨ Nat.card (Sylow 7 G) = 15) :
    HasNormalPrime 5 G ∨ ∃ N : Subgroup G, N.Normal ∧
      (Nat.card N = 2 ∨ Nat.card N = 4 ∨ Nat.card N = 8) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP (T : Sylow 7 G) : Nat.card T = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 120) hG (by decide)).1
  let X := Sylow 7 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  let S := H.map f
  have hH : Nat.card H * Nat.card X = 840 := by
    have hh := H.card_mul_index
    change Nat.card H * (normalizer (P : Set G)).index = _ at hh
    rwa [← P.card_eq_index_normalizer, hG] at hh
  have hKH : f.ker ≤ H := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm X => u P) (MonoidHom.mem_ker.mp hx)
  have hnot : ¬ 7 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rcases hcount with h | h <;> rw [h] <;> decide)
  have hdK : Nat.card f.ker ∣ Nat.card H := Subgroup.card_dvd_of_le hKH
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
  have hCC : Nat.card C = 7 := by rw [hC, Nat.card_zpowers, hfz']
  have hSle : S ≤ normalizer (C : Set (Perm X)) := Subgroup.le_normalizer_map f
  have hcop : (Nat.card f.ker).Coprime 7 :=
    ((Nat.prime_seven.coprime_iff_not_dvd).mpr hnot).symm
  rcases hcount with h8 | h15
  · have hX₈ : Fintype.card X = 8 := Nat.card_eq_fintype_card.symm.trans h8
    have hH' : Nat.card H = 105 := by
      have h := hH
      change Nat.card X = 8 at h8
      rw [h8] at h
      omega
    have hS₄₂ : Nat.card S ∣ 42 := (Subgroup.card_dvd_of_le hSle).trans
      (card_normalizer_prime_perm_succ_dvd Nat.prime_seven hX₈ C hCC)
    have hd105 : Nat.card f.ker ∣ 105 := hH' ▸ hdK
    have hK₁₅ : Nat.card f.ker ∣ 15 := hcop.dvd_of_dvd_mul_left hd105
    have h5 : 5 ∣ Nat.card f.ker * Nat.card S := by rw [hprod, hH']; decide
    have h5K : 5 ∣ Nat.card f.ker := (Nat.prime_five.dvd_mul.mp h5).resolve_right
      (fun hd => (by decide : ¬ 5 ∣ 42) (hd.trans hS₄₂))
    have htest : ∀ d : Fin 16, (d : ℕ) ∣ 15 → 5 ∣ (d : ℕ) →
        (d : ℕ) = 5 ∨ (d : ℕ) = 15 := by decide +kernel
    have hK := htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK₁₅)⟩ hK₁₅ h5K
    exact Or.inl (has_normal_five_of_kernel_order_five_or_fifteen f.ker hK)
  · have hX₁₅ : Fintype.card X = 15 := Nat.card_eq_fintype_card.symm.trans h15
    have hH' : Nat.card H = 56 := by
      have h := hH
      change Nat.card X = 15 at h15
      rw [h15] at h
      omega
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
    have hsupport := support_card_fourteen_of_card_fixedPoints_one hX₁₅ (f z) hfixcard
    have hS₅₈₈ : Nat.card S ∣ 588 := (Subgroup.card_dvd_of_le hSle).trans
      (card_normalizer_two_seven_cycles_dvd hX₁₅ C (f z) hC hfz' hsupport)
    have hd56 : Nat.card f.ker ∣ 56 := hH' ▸ hdK
    have hK₈ : Nat.card f.ker ∣ 8 := hcop.dvd_of_dvd_mul_left hd56
    have hKne : Nat.card f.ker ≠ 1 := by
      intro he
      have h := hprod
      rw [he, one_mul, hH'] at h
      exact (by decide : ¬ 56 ∣ 588) (h ▸ hS₅₈₈)
    have htest : ∀ d : Fin 9, (d : ℕ) ∣ 8 → (d : ℕ) ≠ 1 →
        (d : ℕ) = 2 ∨ (d : ℕ) = 4 ∨ (d : ℕ) = 8 := by decide +kernel
    have hK := htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK₈)⟩ hK₈ hKne
    exact Or.inr ⟨f.ker, inferInstance, hK⟩

/-- Every group of order 840 has a normal subgroup of order five or seven. -/
theorem order840_normal_five_or_seven (G : FiniteGrp.{0}) (hG : Nat.card G = 840) :
    HasNormalPrime 5 G ∨ HasNormalPrime 7 G := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP : Nat.card P = 7 ∧ P.index = 120 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 120) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 120 := hP.2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 121, (d : ℕ) ∣ 120 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ ((d : ℕ) = 8 ∨ (d : ℕ) = 15) ∨ (d : ℕ) = 120 := by decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 7 G) with h | h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inr ⟨P, P.normal_of_subsingleton, hP.1⟩
  · rcases order840_short_sylow_action G hG h with h | ⟨K, hn, hK⟩
    · exact Or.inl h
    · let : K.Normal := hn
      exact order840_normal_five_or_seven_of_small_kernel G hG K hK
  · let H := normalizer (P : Set G)
    have hH : Nat.card H = 7 := by
      change Nat.card (Sylow 7 G) = 120 at h
      have hidx : H.index = 120 := P.card_eq_index_normalizer.symm.trans h
      have hh := H.card_mul_index
      rw [hidx, hG] at hh
      omega
    have hEq : (P : Subgroup G) = H := eq_of_le_of_card_ge le_normalizer (hH.trans hP.1.symm).le
    let : IsCyclic P := isCyclic_of_prime_card hP.1
    have hcentral : H ≤ centralizer (P : Set G) := by
      rw [← hEq]
      intro x hx
      exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
        congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : P) ⟨x, hx⟩)
    let N := (MonoidHom.transferSylow P hcentral).ker
    have hc : N.IsComplement' (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hN : Nat.card N = 120 := hc.index_eq_card.symm.trans hP.2
    exact (order840_not_self_normalizing_of_normal_order_one_hundred_twenty P N hP.1 hN hEq.symm).elim

end Erdos1160

/-- info: 'Erdos1160.order840_normal_five_or_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order840_normal_five_or_seven
