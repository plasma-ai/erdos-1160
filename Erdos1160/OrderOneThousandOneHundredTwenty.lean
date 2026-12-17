module

public import Erdos1160.NormalPrime
import Erdos1160.FourSylowThree
import Erdos1160.OrderOneHundredSixty
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderTwoHundredTwentyFour
import all Erdos1160.OrderFiveHundredFourSimpleIndex

/-!
# Groups of order eleven hundred twenty

When the Sylow seven action has eight points, its kernel has a
characteristic subgroup of order five. In either normal-prime family,
an action on the prime kernel kills the other odd Sylow subgroup of
the complement.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem exists_normal_five_of_normal_card_dvd_twenty
    {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    (hKd : Nat.card K ∣ 20) (hK5 : 5 ∣ Nat.card K) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨m, hm⟩ := hK5
  have hd : m ∣ 4 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp (hm ▸ hKd)
  let P : Sylow 5 K := default
  have hP : Nat.card P = 5 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hm
      (fun h => (by decide : ¬ 5 ∣ 4) (h.trans hd))
  have hs4 : Nat.card (Sylow 5 K) ∣ 4 := (hP.2 ▸ P.card_dvd_index).trans hd
  have htest : ∀ d : Fin 5, (d : ℕ) ∣ 4 → (d : ℕ) ≡ 1 [MOD 5] → (d : ℕ) = 1 := by
    decide +kernel
  have hs : Nat.card (Sylow 5 K) = 1 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hs4)⟩ hs4 (card_sylow_modEq_one 5 K)
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP.1⟩

/-- The eight-point Sylow seven action forces a normal subgroup of order
five when the stabilizer order divides 140 and is divisible by five. -/
theorem exists_normal_five_of_sylow_seven_degree_eight
    {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)] (P : Sylow 7 G)
    (hP : ∀ Q : Sylow 7 G, Nat.card Q = 7) (hc : Nat.card (Sylow 7 G) = 8)
    (hNd : Nat.card (Subgroup.normalizer (P : Set G)) ∣ 140)
    (hN5 : 5 ∣ Nat.card (Subgroup.normalizer (P : Set G))) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 5 := by
  classical
  let N := Subgroup.normalizer (P : Set G)
  let v := MulAction.toPermHom G (Sylow 7 G)
  let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin _).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp v
  have hker : f.ker = v.ker := by
    ext x
    change e.permCongrHom (v x) = 1 ↔ v x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hle : f.ker ≤ N := by
    rw [hker]
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm (Sylow 7 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hkprime : ¬ 7 ∣ Nat.card f.ker := by
    rw [hker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [hc]; decide)
  let s := f.comp (P : Subgroup G).subtype
  have hsP : Nat.card s.ker ∣ 7 := by
    have h := s.ker.card_subgroup_dvd_card
    change Nat.card s.ker ∣ Nat.card P at h
    rwa [hP P] at h
  have hsmap : s.ker.map (P : Subgroup G).subtype ≤ f.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsker : Nat.card s.ker = 1 := by
    rcases (Nat.dvd_prime Nat.prime_seven).mp hsP with h | h
    · exact h
    · have hC := (Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective :
          Nat.card (s.ker.map (P : Subgroup G).subtype) = Nat.card s.ker)
      exact (hkprime (hC.trans h ▸ Subgroup.card_dvd_of_le hsmap)).elim
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 7 := by
    have h := Subgroup.card_ker_mul_card_range s
    rw [hsker, one_mul, hP P] at h
    rwa [show s.range = C by
      change (f.comp (P : Subgroup G).subtype).range = _
      rw [MonoidHom.range_comp, Subgroup.range_subtype]] at h
  let u := f.comp N.subtype
  have hu : u.range ≤ Subgroup.normalizer (C : Set (Perm (Fin 8))) := by
    change (f.comp N.subtype).range ≤ _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.le_normalizer_map f
  have hU : Nat.card u.range ∣ 42 := (Subgroup.card_dvd_of_le hu).trans
    (card_normalizer_order_seven_perm_eight_dvd C hC)
  have hcard : Nat.card u.ker = Nat.card f.ker :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have huN := Subgroup.card_ker_mul_card_range u
  rw [hcard] at huN
  have hk140 : Nat.card f.ker ∣ 140 :=
    (show Nat.card f.ker ∣ Nat.card N from huN ▸ dvd_mul_right _ _).trans hNd
  have hkd : Nat.card f.ker ∣ 20 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hkprime).symm.dvd_of_dvd_mul_left hk140
  have hk5 : 5 ∣ Nat.card f.ker := by
    have hd5 : 5 ∣ Nat.card f.ker * Nat.card u.range := huN.symm ▸ hN5
    exact (Nat.prime_five.dvd_mul.mp hd5).resolve_right fun h =>
      (by decide : ¬ 5 ∣ 42) (h.trans hU)
  exact exists_normal_five_of_normal_card_dvd_twenty f.ker hkd hk5

/-- Every group of order 1120 has a normal subgroup of order five or seven. -/
theorem order1120_normal_five_or_seven {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1120) :
    (∃ R : Subgroup G, R.Normal ∧ Nat.card R = 5) ∨
      (∃ R : Subgroup G, R.Normal ∧ Nat.card R = 7) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 160 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 160) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 160 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 161, (d : ℕ) ∣ 160 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 8 := by decide +kernel
  have hc : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 7 G)
  rcases hc with h1 | h8
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Or.inr ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 140 := by
      have h := (Subgroup.normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer, h8, hG] at h
      omega
    exact Or.inl (exists_normal_five_of_sylow_seven_degree_eight P (fun Q => (hP Q).1)
      h8 (hN ▸ dvd_rfl) (hN ▸ (by decide : 5 ∣ 140)))

/-- At most 278400 isomorphism classes have order 1120. -/
theorem g_one_thousand_one_hundred_twenty_le : g 1120 ≤ 278400 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 5) 1120
  let B := classesWith (HasNormalPrime 7) 1120
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1120} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1120_normal_five_or_seven hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 32 * g 224 := by
    apply normal_prime_classes_le_of_actions_le 5 224 32 (by decide)
    intro Q hQ
    let P : Sylow 7 Q := default
    have hP : Nat.card P = 7 ∧ P.index = 32 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 32) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2
  have hB : B.ncard ≤ 32 * g 160 := by
    apply normal_prime_classes_le_of_actions_le 7 160 32 (by decide)
    intro Q hQ
    let P : Sylow 5 Q := default
    have hP : Nat.card P = 5 ∧ P.index = 32 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 32) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 32 * g 224 + 32 * g 160 := Nat.add_le_add hA hB
    _ ≤ 278400 := Nat.add_le_add
      (Nat.mul_le_mul_left 32 g_two_hundred_twenty_four_le)
      (Nat.mul_le_mul_left 32 g_one_hundred_sixty_le)

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_one_hundred_twenty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_one_hundred_twenty_le
