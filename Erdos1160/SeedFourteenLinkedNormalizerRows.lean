module

public import Erdos1160.LinkedSylowNormalizerIncidence
public import Erdos1160.Definitions
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

private theorem linked_normalizers_zero {n p q t a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hn : 2 < n) (h2 : 2 ∣ n)
    (hep : n = p * a) (heq : n = q * b) (het : n = t * c)
    (ha : ¬ p ∣ a) (hb : ¬ q ∣ b) (hc : ¬ t ∣ c)
    (htest : ∀ r ∈ a.divisors, primeSylowIncidenceConditions 3 n p r →
      ∀ s ∈ b.divisors, primeSylowIncidenceConditions 3 n q s → linkedSylowIncidence n p q r s →
      ∀ w ∈ c.divisors, primeSylowIncidenceConditions 3 n t w → ¬linkedSylowIncidence n p t r w) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hemt : {G : FiniteGrp.{0} | Nat.card G = n ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG,hs⟩
    let : IsSimpleGroup G := hs
    let : Fact p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    let : Fact t.Prime := ⟨ht⟩
    have hns : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
      rw [hG] at h
      omega
    let P : Sylow p G := default
    let Q : Sylow q G := default
    let T : Sylow t G := default
    have hin (S : Sylow p G) := actual_incidence_conditions 3 hn hG hep ha hns S
    obtain ⟨hQ,hM,hs,hcondS⟩ := actual_incidence_conditions 3 hn hG heq hb hns Q
    obtain ⟨hT,hL,hw,hcondW⟩ := actual_incidence_conditions 3 hn hG het hc hns T
    have h₁ := linkedSylowIncidence_of_actual (fun S => (hin S).1) (fun S => (hin S).2.1) Q hQ hM
    have h₂ := linkedSylowIncidence_of_actual (fun S => (hin S).1) (fun S => (hin S).2.1) T hT hL
    exact htest _ (hin P).2.2.1 (hin P).2.2.2 _ hs hcondS h₁ _ hw hcondW h₂
  simp [gWith,hemt]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem gWith_order12320_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 12320 = 0 :=
  linked_normalizers_zero (p := 5) (q := 7) (t := 11) (a := 2464) (b := 1760) (c := 1120)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem gWith_order15312_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 15312 = 0 :=
  linked_normalizers_zero (p := 3) (q := 11) (t := 29) (a := 5104) (b := 1392) (c := 528)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end Erdos1160.SeedFourteen
