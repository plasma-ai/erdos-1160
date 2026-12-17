module

public import Erdos1160.SmallPrimeCoreQuotient
public import Erdos1160.GroupExtensionQuotientCount
public import Erdos1160.PrimeGeneratorExtensionCount
public import Erdos1160.FrattiniFourthPower
public import Erdos1160.BinaryFourthPowerCount
public import Erdos1160.SmallPrimeNormalTwo
import Erdos1160.OrderFourAndSix
import Erdos1160.PrimeTimesSmaller
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Extension counts at small odd-prime parts
-/

@[expose] public section

namespace Erdos1160

private theorem small_prime_generator_count_data {p : ℕ} (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    p.Prime ∧ 4 < p ∧ p ≤ 13 ∧ Nat.Coprime 2 p := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

private theorem gWith_small_prime_involution_extension_le {p : ℕ} (n : ℕ) (Q : FiniteGrp.{0})
    (hsmall : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (hQ : Nat.card Q = p * 2) (hgen : HasPrimeQuotientGenerators 2 p Q) :
    gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * (p * 2)) ≤
      g (2 ^ n) * 2 ^ (n ^ 2 / 2 + 17 * n + 2) := by
  obtain ⟨hpPrime, _, hpMax, hpCoprime⟩ := small_prime_generator_count_data hsmall
  let : Fact p.Prime := ⟨hpPrime⟩
  obtain ⟨q, hq, h0, hq1⟩ := hgen
  have hp : q 1 ^ p = 1 := hq1 ▸ pow_orderOf_eq_one (q 1)
  have hc : (2 ^ n).Coprime p := hpCoprime.pow_left _
  have h := gWith_extensionOfKernelOrder_le_of_involution_defects Q q hq h0 hp hc
    (fun N hN => card_mulAut_frattini_involutive_le_of_card N (IsPGroup.of_card hN) hN)
    (fun _ hN R => card_sylow_small_prime_mulAut_le_four_pow hsmall hN R)
  rw [hQ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at h
  let U := n ^ 2 / 2
  have hA : 4 * (n + 1) * 2 ^ U ≤ 2 ^ (U + n + 2) := by
    calc
      _ ≤ 4 * 2 ^ n * 2 ^ U :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := n)))
      _ = _ := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]; congr 1; omega
  have hB : 4 ^ n = (2 : ℕ) ^ (2 * n) := by rw [pow_mul]; rfl
  refine h.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))).trans ?_)
  rw [hB, ← pow_add, ← pow_mul, ← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have hpBound := Nat.mul_le_mul_left n (show p + 4 ≤ 17 by omega)
  dsimp [U]
  nlinarith only [hpBound]

private theorem gWith_small_prime_fourth_root_extension_le {p : ℕ} (n : ℕ) (Q : FiniteGrp.{0})
    (hsmall : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13)
    (hQ : Nat.card Q = p * 4) (hgen : HasPrimeQuotientGenerators 4 p Q) :
    gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * (p * 4)) ≤
      g (2 ^ n) * 2 ^ (3 * n ^ 2 / 4 + (4 * p + 5) * n + 6) := by
  obtain ⟨hpPrime, _, _, hpCoprime⟩ := small_prime_generator_count_data hsmall
  let : Fact p.Prime := ⟨hpPrime⟩
  obtain ⟨q, hq, h4, hq1⟩ := hgen
  have hq4 : q 0 ^ 4 = 1 := h4 ▸ pow_orderOf_eq_one (q 0)
  have hp : q 1 ^ p = 1 := hq1 ▸ pow_orderOf_eq_one (q 1)
  have hc : (2 ^ n).Coprime p := hpCoprime.pow_left _
  have h := gWith_extensionOfKernelOrder_le_of_coprime_generator Q q hq hp hc
    (fun N e => (frattiniQuotientMulAut N e) ^ 4 = 1)
    (fun _ _ hN S _ hx => frattiniQuotientMulAut_extension_lift_fourth_eq_one
      (IsPGroup.of_card hN) S (hx.symm ▸ hq4))
    (fun N hN => card_mulAut_frattini_fourth_root_le_of_card N (IsPGroup.of_card hN) hN
      (fun V => @card_binary_linear_equiv_pow_four_eq_one_le V))
    (fun _ hN R => card_sylow_small_prime_mulAut_le_four_pow hsmall hN R)
  rw [hQ] at h
  let U := 3 * n ^ 2 / 4
  have hA : 64 * (n + 1) ^ 3 * 2 ^ U ≤ 2 ^ (U + 3 * n + 6) := by
    calc
      _ ≤ 64 * (2 ^ n) ^ 3 * 2 ^ U := by
        gcongr
        exact Nat.lt_two_pow_self
      _ = _ := by rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hB : 4 ^ n = (2 : ℕ) ^ (2 * n) := by rw [pow_mul]; rfl
  refine h.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))).trans ?_)
  rw [hB, ← pow_add, ← pow_mul, ← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  apply le_of_eq
  dsimp [U]
  ring

private def SmallPrimeCoreExtension (p b a : ℕ) (E : FiniteGrp.{0}) : Prop :=
  b ≤ a ∧ ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * p ∧ HasPrimeQuotientGenerators (2 ^ b) p Q ∧
    ExtensionOfKernelOrder (2 ^ (a - b)) Q E

private theorem gWith_small_prime_core_extension_le (p b a B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * p → HasPrimeQuotientGenerators (2 ^ b) p Q →
      gWith (ExtensionOfKernelOrder (2 ^ (a - b)) Q) (2 ^ (a - b) * (2 ^ b * p)) ≤ B) :
    gWith (SmallPrimeCoreExtension p b a) (p * 2 ^ a) ≤ g (2 ^ b * p) * B := by
  by_cases hba : b ≤ a
  · have horder : 2 ^ (a - b) * (2 ^ b * p) = p * 2 ^ a := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hba, mul_comm]
    rw [← horder]
    change gWith (fun E => SmallPrimeCoreExtension p b a E) _ ≤ _
    simp only [SmallPrimeCoreExtension, hba, true_and]
    exact gWith_extensionOfKernelOrder_by_quotient_le (fun Q => HasPrimeQuotientGenerators (2 ^ b) p Q)
        (2 ^ (a - b)) (2 ^ b * p) B (fun _ _ e h => h.of_mulEquiv e) hB
  · simp [gWith, SmallPrimeCoreExtension, hba]

private theorem gWith_small_prime_nonnormal_two_le_core_extensions {p a : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    gWith (fun E => ¬ HasNormalSylowTwo E) (p * 2 ^ a) ≤
      gWith (SmallPrimeCoreExtension p 1 a) (p * 2 ^ a) + gWith (SmallPrimeCoreExtension p 2 a) (p * 2 ^ a) := by
  have hcover : classesWith (fun E => ¬ HasNormalSylowTwo E) (p * 2 ^ a) ⊆
      classesWith (SmallPrimeCoreExtension p 1 a) (p * 2 ^ a) ∪
        classesWith (SmallPrimeCoreExtension p 2 a) (p * 2 ^ a) := by
    rintro _ ⟨E, ⟨hE, hN⟩, rfl⟩
    let P : Sylow 2 E := default
    obtain ⟨b, hba, hb, hQ, hk, hgen⟩ := small_prime_sylow_core_quotient_generators P hp
      (hE.trans (mul_comm _ _)) (fun hP => hN ⟨P, hP⟩)
    let Q := FiniteGrp.of (E ⧸ P.normalCore)
    have hE' : SmallPrimeCoreExtension p b a E := ⟨hba, Q, hQ, hgen,
      hk ▸ extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl _)⟩
    rcases hb with rfl | rfl
    · exact Or.inl ⟨E, ⟨hE, hE'⟩, rfl⟩
    · exact Or.inr ⟨E, ⟨hE, hE'⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
    (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)

/-- A nonnormal Sylow two-subgroup at each of the four small odd primes
leaves two possible core sizes. The fourth-root weight uses a bound on its
prime-dependent coefficient. -/
theorem gWith_small_prime_nonnormal_two_le_of_bound {p a L : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) (hL : 4 * p + 5 ≤ L) :
    gWith (fun E => ¬ HasNormalSylowTwo E) (p * 2 ^ a) ≤
      2 ^ ((a - 1) ^ 2 / 2 + 17 * (a - 1) + 3) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + L * (a - 2) + 9) * g (2 ^ (a - 2)) := by
  obtain ⟨hpPrime, hpMin, _⟩ := small_prime_generator_count_data hp
  let n := a - 1
  let m := a - 2
  have h2 : g (2 * p) ≤ 2 := g_twice_prime_le_two hpPrime (by omega)
  have h4 : g (4 * p) ≤ 8 := by
    simpa only [mul_comm p 4, g_four] using g_prime_mul_le_of_lt hpPrime (by decide : 0 < 4) hpMin
  have hg2 := gWith_small_prime_core_extension_le p 1 a (g (2 ^ n) * 2 ^ (n ^ 2 / 2 + 17 * n + 2))
    (fun Q hQ hgen => by
      change gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * (2 * p)) ≤ _
      rw [mul_comm 2 p]
      exact gWith_small_prime_involution_extension_le n Q hp (hQ.trans (mul_comm 2 p)) hgen)
  have hg4 := gWith_small_prime_core_extension_le p 2 a (g (2 ^ m) * 2 ^ (3 * m ^ 2 / 4 + L * m + 6))
    (fun Q hQ hgen => by
      change gWith (ExtensionOfKernelOrder (2 ^ m) Q) (2 ^ m * (4 * p)) ≤ _
      rw [mul_comm 4 p]
      have h := gWith_small_prime_fourth_root_extension_le m Q hp (hQ.trans (mul_comm 4 p)) hgen
      have hcoeff := Nat.mul_le_mul_right m hL
      exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
  refine (gWith_small_prime_nonnormal_two_le_core_extensions (a := a) hp).trans (Nat.add_le_add ?_ ?_)
  · refine hg2.trans ((Nat.mul_le_mul_right _ h2).trans_eq ?_)
    rw [show (n ^ 2 / 2 + 17 * n + 3) = n ^ 2 / 2 + 17 * n + 2 + 1 by omega, pow_succ]
    ring
  · refine hg4.trans ((Nat.mul_le_mul_right _ h4).trans_eq ?_)
    conv_rhs =>
      rw [show (3 * m ^ 2 / 4 + L * m + 9) = 3 * m ^ 2 / 4 + L * m + 6 + 3 by omega,
        pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    ring

/-- A nonnormal Sylow two-subgroup at each of the four small odd primes
leaves two possible core sizes with uniform weights. -/
theorem gWith_small_prime_nonnormal_two_le {p a : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) :
    gWith (fun E => ¬ HasNormalSylowTwo E) (p * 2 ^ a) ≤
      2 ^ ((a - 1) ^ 2 / 2 + 17 * (a - 1) + 3) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + 57 * (a - 2) + 9) * g (2 ^ (a - 2)) :=
  gWith_small_prime_nonnormal_two_le_of_bound hp (by omega)

end Erdos1160

/-- info: 'Erdos1160.gWith_small_prime_nonnormal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_small_prime_nonnormal_two_le

/-- info: 'Erdos1160.gWith_small_prime_nonnormal_two_le_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_small_prime_nonnormal_two_le_of_bound
