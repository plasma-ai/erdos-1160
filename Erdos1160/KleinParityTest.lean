module

public import Erdos1160.KleinPrimeCentralizer
public import Erdos1160.SylowParity

/-! # Testing the centralizer and degree constraints together -/

@[expose] public section

open Subgroup Erdos1160.CharacterRows Erdos1160.SeedThirteen Erdos1160.SeedFifteen

namespace Erdos1160.Klein

def Conflict (n m p r t : ℕ) : Prop :=
  let c := n / r / (p * t)
  (¬ 2 ∣ r ∧ ¬ 2 ∣ p * c) ∨
    (2 ∣ p * c ∧ sectionTest m (fun k _ => decide (p ∣ 4 * k)) = false) ∨
    (2 ∣ n / r ∧ c.Prime ∧ ¬ 2 ∣ c ∧ ¬ 2 ∣ p * c ∧
      sectionTest m (fun k d => decide (¬ p ∣ 4 * k ∧ (2 ∣ d ∨ p < d))) = false)

instance (n m p r t : ℕ) : Decidable (Conflict n m p r t) := by
  unfold Conflict
  infer_instance

def CentralizerTest (n m p a : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 10 n p r →
    ∀ t ∈ socleFactoredDivisors (p - 1), Compatible n p r t → Conflict n m p r t

instance (n m p a : ℕ) : Decidable (CentralizerTest n m p a) := by
  unfold CentralizerTest
  infer_instance

theorem zero_of_centralizer_test {n m p a : ℕ} (hm : 1 < m) (ho : ¬ 2 ∣ m)
    (hn : n = 4 * m) (hp : p.Prime) (hp₂ : p ≠ 2) (he : n = p * a) (ha : ¬ p ∣ a)
    (ht : CentralizerTest n m p a) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  have hgt : 2 < n := by omega
  have h₂ : 2 ∣ n := by omega
  apply simple_count_zero_of_false hgt h₂
  intro G _ _ _ hG hns
  let : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p G := default
  obtain ⟨hQ, hN, hr, hi, t, hb, hchoice, hC⟩ :=
    compatible_choice hgt h₂ he ha hG hns Q
  have test := ht _ hr hi t hb hchoice
  unfold Conflict at test
  dsimp only at test
  rcases test with ⟨hod, hc⟩ | ⟨hc, hx⟩ | ⟨heven, hc, hc₂, hodd, hx⟩
  · exact hc (hC ▸ even_centralizer_of_odd_count Q hp₂ hQ (hG ▸ h₂) hod)
  · have h := possible_of_simple hm ho (hG.trans hn) hns (fun k _ => decide (p ∣ 4 * k))
      (fun _ _ _ _ S _ _ _ => decide_eq_true ((S.centralizer_even Q hQ).mp (hC ▸ hc)))
    exact Bool.false_ne_true (hx.symm.trans h.test)
  · have h := possible_of_simple hm ho (hG.trans hn) hns
      (fun k d => decide (¬ p ∣ 4 * k ∧ (2 ∣ d ∨ p < d))) (by
        intro P z K j S χ hne hpos
        refine decide_eq_true ⟨?_, or_iff_not_imp_left.mpr ?_⟩
        · exact fun hd => hodd (hC ▸ (S.centralizer_even Q hQ).mpr hd)
        · exact S.degree_gt_prime hns Q hQ (hN ▸ heven) hC hc hc₂ χ hne hpos)
    exact Bool.false_ne_true (hx.symm.trans h.test)

end Erdos1160.Klein

/-- info: 'Erdos1160.Klein.zero_of_centralizer_test' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Klein.zero_of_centralizer_test
