module

public import Erdos1160.RepeatedSylowTerminalCoverage
public import Erdos1160.CollectiveSocleCensus

@[expose] public section

namespace Erdos1160

/-- The number of repeated cycles can grow with the prime, uniformly in the order and type of the group. -/
theorem repeated_sylow_budget_of_growing_prime {S : FiniteGrp.{0}} {p k : ℕ}
    (hp : p.Prime) (ho : Odd p) (hk : 0 < k) (P : Sylow p S) (hP : Nat.card P = p)
    (hc : Nat.card (Sylow p S) = k*p+1) (hgrow : 2^(k+1)*(k+1)^2 ≤ p) :
    HasRepeatedSylowBinaryBudget 0 S := by
  have hd : p ∣ Nat.card S := hP ▸ P.toSubgroup.card_subgroup_dvd_card
  have hodd : p ∣ oddPart (Nat.card S) := by
    apply ((Nat.coprime_two_right.mpr ho).pow_right ((Nat.card S).factorization 2)).dvd_of_dvd_mul_left
    rwa [two_pow_mul_oddPart]
  have hpq := Nat.le_of_dvd (odd_oddPart Nat.card_pos.ne').pos hodd
  refine ⟨p,k,hp,ho,hk,P,hP,hc,?_⟩
  rw [pow_zero,one_mul]
  calc
    _ ≤ 2*((k+1)*(k*p+1)*2^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (repeated_sylow_linear_binary_parts_le hk hp) (pow_factorial_factorization_le_two_pow Nat.prime_two k))
    _ ≤ 2*((k+1)*((k+1)*p)*2^k) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_left hp.pos _
    _ = (2^(k+1)*(k+1)^2)*p := by ring
    _ ≤ p^2 := by simpa only [pow_two] using Nat.mul_le_mul_right p hgrow
    _ ≤ _ := Nat.pow_le_pow_left hpq _

/-- The collective rank test does not certify the one-factor order-7920 profile for any rank allowing a nonabelian group. -/
theorem not_collectiveSocleBounds_order7920_of_two_le {a : ℕ → ℕ} (h : 2 ≤ a 7920) :
    ¬ CollectiveSocleBounds a (fun _ : Fin 1 => 7920) := by
  intro hh
  have hb := hh.2
  simp only [Fin.prod_univ_one] at hb
  rw [show ordProj[2] 7920 = 16 by decide +kernel,show oddPart 7920 = 495 by rw [oddPart]; decide +kernel,
    show ordProj[2] (1 : ℕ).factorial = 1 by decide +kernel,Nat.mul_one] at hb
  have hd := (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0 < 7920) h)).trans hb
  exact (by decide : ¬16*7920^2 ≤ 495^2) hd

end Erdos1160
