module

public import Erdos1160.Definitions
public import Mathlib.Algebra.Group.Subgroup.Defs

import Erdos1160.FourSylowThree
import Erdos1160.OrderEightyTight
import Erdos1160.OrderSevenHundredSixtySylow
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderThreeHundredEightySylow
import Erdos1160.PrimeCycleNormalizer

/-!
# Groups of order one thousand five hundred twenty

An action on twenty Sylow nineteen subgroups has kernel of order two or
four. The quotient then has a normal Sylow nineteen subgroup, and its
preimage has a characteristic Sylow nineteen subgroup.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem lift_normal_nineteen_of_small_kernel {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1520) (K : Subgroup G) [K.Normal] (hK : Nat.card K = 2 ∨ Nat.card K = 4) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 19 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hQ : Nat.card (G ⧸ K) = 760 ∨ Nat.card (G ⧸ K) = 380 := by
    have h := K.card_mul_index
    rw [K.index_eq_card, hG] at h
    rcases hK with hk | hk <;> rw [hk] at h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  obtain ⟨R, hRn, hR⟩ : ∃ R : Subgroup (G ⧸ K), R.Normal ∧ Nat.card R = 19 := by
    rcases hQ with h | h
    · exact order760_has_normal_nineteen order380_has_normal_nineteen h
    · exact order380_has_normal_nineteen h
  let : R.Normal := hRn
  let H := R.comap (QuotientGroup.mk' K)
  have hi : H.index = 40 ∨ H.index = 20 := by
    change (R.comap _).index = 40 ∨ (R.comap _).index = 20
    rw [R.index_comap_of_surjective (QuotientGroup.mk'_surjective _), R.index_eq_card_div, hR]
    rcases hQ with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have hH : Nat.card H = 38 ∨ Nat.card H = 76 := by
    have h := H.card_mul_index
    rw [hG] at h
    rcases hi with hi | hi <;> rw [hi] at h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let P : Sylow 19 H := default
  have hP : Nat.card P = 19 ∧ P.index ≤ 4 := by
    rcases hH with h | h
    · have hdata : Nat.card P = 19 ∧ P.index = 2 :=
        sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2) h (by decide)
      exact ⟨hdata.1, hdata.2 ▸ (by decide : (2 : ℕ) ≤ 4)⟩
    · have hdata : Nat.card P = 19 ∧ P.index = 4 :=
        sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 4) h (by decide)
      exact ⟨hdata.1, hdata.2.le⟩
  have hcard : Nat.card (Sylow 19 H) ≤ 4 :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (P : Subgroup H).index_ne_zero_of_finite) P.card_dvd_index).trans hP.2
  have hm := card_sylow_modEq_one 19 H
  change Nat.card (Sylow 19 H) % 19 = 1 % 19 at hm
  have hs : Nat.card (Sylow 19 H) = 1 := by omega
  let : Subsingleton (Sylow 19 H) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup H).Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨(P : Subgroup H).map H.subtype, inferInstance,
    (Subgroup.card_map_of_injective H.subtype_injective).trans hP.1⟩

/-- Every group of order 1520 has a normal subgroup of order nineteen. -/
theorem order1520_has_normal_nineteen {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 1520) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = 19 := by
  classical
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 G := default
  have hP (Q : Sylow 19 G) : Nat.card Q = 19 ∧ Q.index = 80 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 80) hG (by decide)
  have hd : Nat.card (Sylow 19 G) ∣ 80 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 81, (d : ℕ) ∣ 80 → (d : ℕ) ≡ 1 [MOD 19] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 20 := by decide +kernel
  have hc : Nat.card (Sylow 19 G) = 1 ∨ Nat.card (Sylow 19 G) = 20 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 19 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 19 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let v := MulAction.toPermHom G (Sylow 19 G)
  let M := Subgroup.normalizer (P : Set G)
  have hle : v.ker ≤ M := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm (Sylow 19 G) => x P) (MonoidHom.mem_ker.mp hg)
  have hM : Nat.card M = 76 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    change Nat.card M * 20 = 1520 at h
    omega
  have hkd : Nat.card v.ker ∣ 76 := hM ▸ Subgroup.card_dvd_of_le hle
  have hkprime : ¬ 19 ∣ Nat.card v.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hkfour : Nat.card v.ker ∣ 4 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mpr hkprime).symm.dvd_of_dvd_mul_left
      (show Nat.card v.ker ∣ 19 * 4 from hkd)
  have hdivfour : ∀ d : Fin 5, (d : ℕ) ∣ 4 → (d : ℕ) = 1 ∨ (d : ℕ) = 2 ∨ (d : ℕ) = 4 := by
    decide
  have hcases := hdivfour ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkfour)⟩ hkfour
  rcases hcases with hk | hk
  · let e : Sylow 19 G ≃ Fin 20 := (Finite.equivFin _).trans (finCongr hc)
    let f := e.permCongrHom.toMonoidHom.comp v
    have hv : Function.Injective v :=
      (MonoidHom.ker_eq_bot_iff v).mp (v.ker.eq_bot_of_card_eq hk)
    have hf : Function.Injective f := e.permCongrHom.injective.comp hv
    let C := (P : Subgroup G).map f
    have hC : Nat.card C = 19 := (Subgroup.card_map_of_injective hf).trans (hP P).1
    have hdvd : Nat.card (M.map f) ∣ 342 := (Subgroup.card_dvd_of_le (Subgroup.le_normalizer_map f)).trans
      (card_normalizer_of_prime_cycle_dvd (p := 19) C hC)
    rw [Subgroup.card_map_of_injective hf, hM] at hdvd
    exact ((by decide : ¬ 76 ∣ 342) hdvd).elim
  · exact lift_normal_nineteen_of_small_kernel hG v.ker hk

private theorem card_order_eighty_actions_on_nineteen_le (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 80) :
    Nat.card (Q →* MulAut (CyclicPrime 19)) ≤ 16 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A : Sylow 5 Q := default
  have hA : Nat.card A = 5 ∧ A.index = 16 :=
    sylow_card_index_of_card_eq_prime_pow_mul A (a := 1) (k := 16) hQ (by decide)
  exact (card_actions_on_prime_le_index_of_coprime 19 (A : Subgroup Q)
    (by rw [hA.1]; decide)).trans_eq hA.2

/-- There are at most 832 group classes at order 1520. -/
theorem g_one_thousand_five_hundred_twenty_le : g 1520 ≤ 832 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1520} ⊆
      classesWith (HasNormalPrime 19) 1520 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, order1520_has_normal_nineteen hG⟩, rfl⟩
  calc
    _ ≤ gWith (HasNormalPrime 19) 1520 :=
      Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ 16 * g 80 := normal_prime_classes_le_of_actions_le 19 80 16 (by decide)
      card_order_eighty_actions_on_nineteen_le
    _ ≤ _ := Nat.mul_le_mul_left _ g_eighty_le_fifty_two

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_five_hundred_twenty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_five_hundred_twenty_le
