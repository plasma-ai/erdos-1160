module

public import Erdos1160.OddSylowCentralizingInvolution
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order2464And3432Solvable
import Erdos1160.Order1680SimpleNormalizers
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

/-- If a centralizing involution fixes more Sylows than an inverting involution
can fix, the fixed Sylows are the Sylows in its centralizer. Their count divides
the group order. -/
theorem false_of_centralizing_sylow_fixed_count {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p r : ℕ} [Fact p.Prime] (hp : Odd p) (hn : 2 < n) (hG : Nat.card G = n)
    (hP : ∀ Q : Sylow p G, Nat.card Q = p) (hr : Nat.card (Sylow p G) = r) (hgt : 1 < r)
    (P : Sylow p G) (t : G) (ht : orderOf t = 2) (hc : t ∈ centralizer (P : Set G))
    (htest : ∀ m ∈ Finset.range r, m ≡ 1 [MOD p] → m ≡ r [MOD 4] →
      1 + (r - 1) / p < m ∧ ¬m ∣ n) : False := by
  let X := Sylow p G
  have htne : t ≠ 1 := by rintro rfl; simp at ht
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have hlt := order1040_simple_fixedBy_sylow_lt (p := p) htne (hr ▸ hgt)
  have hpmod := card_fixedBy_sylow_modEq_one_of_centralizes P (hP P) hc
  have hfour := simple_involution_card_fixedBy_modEq_four (X := X) (hG ▸ hn) ht2
  rw [hr] at hlt
  change Nat.card (fixedBy X t) ≡ Nat.card (Sylow p G) [MOD 4] at hfour
  rw [hr] at hfour
  obtain ⟨hlarge,hnd⟩ := htest _ (Finset.mem_range.mpr hlt) hpmod hfour
  have hall (Q : Sylow p G) (hQ : Q ∈ fixedBy X t) : t ∈ centralizer (Q : Set G) := by
    have hN := Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ)
    rcases involution_centralizes_or_inverts_prime_subgroup (Q : Subgroup G) (hP Q) ht2 hN with h | h
    · exact h
    · have hu := card_fixedBy_sylow_le_of_inverts Q (hP Q) hp h
      rw [hr] at hu
      exact (hlarge.not_ge hu).elim
  exact hnd (hG ▸ card_fixedBy_dvd_card_of_centralizes P hc hall)

namespace SeedFourteen

theorem simple_zero_of_centralizing_fixed_count {n p a : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hn : 2 < n) (h2 : 2 ∣ n) (he : n = p * a) (ha : ¬p ∣ a)
    (htest : ∀ r ∈ a.divisors, primeSylowIncidenceConditions 3 n p r →
      (¬2 ∣ r ∨ ∀ v ∈ (p - 1).divisors, 1 < v → v ∣ n / r → 2 ∣ n / r / v) ∧
      ∀ m ∈ Finset.range r, m ≡ 1 [MOD p] → m ≡ r [MOD 4] → 1 + (r - 1) / p < m ∧ ¬ m ∣ n) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact p.Prime := ⟨hp⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
      rw [hG] at h
      omega
    have hin (S : Sylow p G) := actual_incidence_conditions 3 hn hG he ha hns S
    let P : Sylow p G := default
    obtain ⟨hP,hN,hr,hcond⟩ := hin P
    obtain ⟨hc,hbad⟩ := htest _ hr hcond
    have hex : ∃ (Q : Sylow p G) (t : G), orderOf t = 2 ∧ t ∈ centralizer (Q : Set G) := by
      rcases hc with ho | hv
      · exact exists_centralizing_involution_of_odd_prime_sylow_count hns (hG ▸ h2) (fun S => (hin S).1) ho
      · obtain ⟨hm,hd,hpos⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
        let v := Nat.card (P : Subgroup G).normalizerMonoidHom.range
        have hvdiv : v ∣ n / Nat.card (Sylow p G) := ⟨_,by rw [← hN,← hm,Nat.mul_comm]⟩
        have hp1 := hp.one_lt
        have hv2 := hv v (Nat.mem_divisors.mpr ⟨hd,by omega⟩) hpos hvdiv
        have hC : 2 ∣ Nat.card (centralizer (P : Set G)) := by
          change 2 ∣ n / Nat.card (Sylow p G) / Nat.card (P : Subgroup G).normalizerMonoidHom.range at hv2
          simpa only [← hN,← hm,Nat.mul_div_cancel _ Nat.card_pos] using hv2
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        obtain ⟨t,ht⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 2 hC
        exact ⟨P,t,(Subgroup.orderOf_coe t).trans ht,t.property⟩
    obtain ⟨Q,t,ht,htQ⟩ := hex
    exact false_of_centralizing_sylow_fixed_count hpo hn hG (fun S => (hin S).1) rfl hcond.1 Q t ht htQ hbad
  simp [gWith,hempty]

end SeedFourteen
end Erdos1160
