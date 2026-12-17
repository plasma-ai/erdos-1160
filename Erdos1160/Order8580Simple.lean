module

public import Erdos1160.LinkedSylowNormalizerIncidence
public import Erdos1160.PrimeSylowCentralizerDivisibility
public import Erdos1160.FullPrimeNormalizerFusion
import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order2464And3432Solvable
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup MulAction
open scoped IsMulCommutative

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem gWith_order8580_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 8580 = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = 8580 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    let : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 8580))
      rw [hG] at h
      omega
    have h₅ (P : Sylow 5 G) := actual_incidence_conditions 3 (by decide : 2 < 8580) hG
      (by decide : 8580 = 5 * 1716) (by decide) hns P
    have h₁₁ (P : Sylow 11 G) := actual_incidence_conditions 3 (by decide : 2 < 8580) hG
      (by decide : 8580 = 11 * 780) (by decide) hns P
    have h₁₃ (P : Sylow 13 G) := actual_incidence_conditions 3 (by decide : 2 < 8580) hG
      (by decide : 8580 = 13 * 660) (by decide) hns P
    have hrow₁₁ : ∀ r ∈ (780 : ℕ).divisors, primeSylowIncidenceConditions 3 8580 11 r → r = 78 := by decide +kernel
    have hrow₁₃ : ∀ r ∈ (660 : ℕ).divisors, primeSylowIncidenceConditions 3 8580 13 r → r = 66 := by decide +kernel
    have hr₁₁ := hrow₁₁ _ (h₁₁ default).2.2.1 (h₁₁ default).2.2.2
    have hr₁₃ := hrow₁₃ _ (h₁₃ default).2.2.1 (h₁₃ default).2.2.2
    let S : Sylow 13 G := default
    have hlink := linkedSylowIncidence_of_actual (fun P => (h₅ P).1) (fun P => (h₅ P).2.1) S (h₁₃ S).1 (h₁₃ S).2.1
    rw [hr₁₃] at hlink
    have hrow₅ : ∀ r ∈ (1716 : ℕ).divisors, primeSylowIncidenceConditions 3 8580 5 r →
        linkedSylowIncidence 8580 5 13 r 66 → r = 66 := by decide +kernel
    have hr₅ := hrow₅ _ (h₅ default).2.2.1 (h₅ default).2.2.2 hlink
    have hC {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
        (hN : Nat.card (normalizer (P : Set G)) = 130) (hp : p = 5 ∨ p = 13) :
        Nat.card (centralizer (P : Set G)) = 65 := by
      obtain ⟨hm,hd,hl⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
      rw [hN] at hm
      let v := Nat.card (P : Subgroup G).normalizerMonoidHom.range
      have hv : v ∣ 130 := ⟨_,by rw [← hm,Nat.mul_comm]⟩
      have htest : ∀ d ∈ (130 : ℕ).divisors, 1 < d → d ∣ p - 1 → d = 2 := by
        rcases hp with rfl | rfl <;> decide
      have hv2 := htest _ (Nat.mem_divisors.mpr ⟨hv,by decide⟩) hl hd
      change Nat.card (centralizer (P : Set G)) * v = 130 at hm
      rw [show v = 2 from hv2] at hm
      omega
    have hN₁₃ (P : Sylow 13 G) : Nat.card (normalizer (P : Set G)) = 130 := by
      rw [(h₁₃ P).2.1,hr₁₃]
    have hC₁₃ (P : Sylow 13 G) := hC P (h₁₃ P).1 (hN₁₃ P) (Or.inr rfl)
    have hC₅ (P : Sylow 5 G) := hC P (h₅ P).1 (by rw [(h₅ P).2.1,hr₅]) (Or.inl rfl)
    let Q : Sylow 11 G := default
    let C := centralizer (Q : Set G)
    have hN₁₁ : Nat.card (normalizer (Q : Set G)) = 110 := by rw [(h₁₁ Q).2.1,hr₁₁]
    have hodd : ¬2 ∣ Nat.card C := by
      intro he
      obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 he
      let t : G := z.val
      have ht : orderOf t = 2 := (Subgroup.orderOf_coe z).trans hz
      have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
      let X := Sylow 13 G
      let F := fixedBy X t
      have hfix := simple_involution_card_fixedBy_modEq_four (X := X) (hG ▸ (by decide : 2 < 8580)) ht2
      change Nat.card F % 4 = Nat.card (Sylow 13 G) % 4 at hfix
      rw [hr₁₃] at hfix
      have hpos : 0 < Nat.card F := by omega
      obtain ⟨v⟩ := (Nat.card_pos_iff.mp hpos).1
      have hN := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp v.property)
      rcases involution_centralizes_or_inverts_prime_subgroup (v.val : Subgroup G) (h₁₃ v.val).1 ht2 hN with h | h
      · have he := (centralizer (v.val : Set G)).orderOf_dvd_natCard h
        rw [ht,hC₁₃] at he
        exact (by decide : ¬2 ∣ 65) he
      · have hle := card_fixedBy_sylow_le_of_inverts v.val (h₁₃ v.val).1 (by decide) h
        change Nat.card F ≤ 1 + (Nat.card (Sylow 13 G) - 1) / 13 at hle
        rw [hr₁₃] at hle
        have hd := dvd_card_fixedBy_of_centralizing_prime_sylow Q (h₁₁ Q).1 t z.property
          (q := 13) (fun W => by rw [hN₁₃ W]; decide)
        change 11 ∣ Nat.card F at hd
        omega
    have hno5 : ¬5 ∣ Nat.card C := by
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := Q) 11 (by rw [(h₁₁ Q).1])
      have he : orderOf (x : G) = 11 := (Subgroup.orderOf_coe x).trans hx
      have hd := not_dvd_element_centralizer_of_prime_sylow (fun P => (h₅ P).1) hC₅ (x : G)
        (by rw [he]; decide)
      exact fun h => hd (h.trans (card_dvd_of_le (centralizer_le (Set.singleton_subset_iff.mpr x.property))))
    obtain ⟨hm,hd,hpos⟩ := order1680_prime_sylow_centralizer_arithmetic hns Q (h₁₁ Q).1
    let v := Nat.card (Q : Subgroup G).normalizerMonoidHom.range
    change Nat.card C * v = _ at hm
    rw [hN₁₁] at hm
    have hCdiv : Nat.card C ∣ 110 := ⟨v,hm.symm⟩
    have hQdiv : 11 ∣ Nat.card C := by
      let : IsCyclic Q := isCyclic_of_prime_card (h₁₁ Q).1
      let : IsMulCommutative Q := (inferInstance : IsCyclic Q).isMulCommutative
      have hle : Q.toSubgroup ≤ C := by
        intro a ha
        exact mem_centralizer_iff.mpr (fun b hb => congrArg Subtype.val (mul_comm (⟨b,hb⟩ : Q) ⟨a,ha⟩))
      exact (h₁₁ Q).1 ▸ card_dvd_of_le hle
    have htab : ∀ d ∈ (110 : ℕ).divisors, 11 ∣ d → ¬2 ∣ d → ¬5 ∣ d → d = 11 := by decide
    have hC11 := htab _ (Nat.mem_divisors.mpr ⟨hCdiv,by decide⟩) hQdiv hodd hno5
    obtain ⟨_,u,_,_,_,_,hu,_,hdiv⟩ := exists_generator_involution_of_full_prime_normalizer (G := G) (p := 11)
      (by decide : 2 < 11) Q.toSubgroup (h₁₁ Q).1 hN₁₁ hC11
    exact not_dvd_element_centralizer_of_prime_sylow (fun P => (h₅ P).1) hC₅ u (by rw [hu]; decide)
      ((by decide : 5 ∣ 11 - 1).trans hdiv)
  simp [gWith,hempty]

end Erdos1160.SeedFourteen
