module

public import Erdos1160.ElementaryOddKernelQuotientCount
import all Erdos1160.OddExtensionFibers

/-!
# Counting abelian odd kernels with a normal Sylow two quotient
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A group has a normal abelian subgroup of order p^r whose quotient has
normal Sylow two. -/
def HasAbelianOddKernelWithNormalSylowTwoQuotient (p r : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ K : Subgroup G, ∃ _ : K.Normal,
    Nat.card K = p ^ r ∧ IsAbelian (FiniteGrp.of K) ∧
      HasNormalSylowTwo (FiniteGrp.of (G ⧸ K))

/-- Group classes with an abelian odd kernel and a quotient with normal
Sylow two can be counted by the kernel classes, quotient classes and
the common bound on the number of extensions. -/
theorem gWith_abelianOddKernel_normalSylowTwoQuotient_le {p a r s B : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ N Q : FiniteGrp.{0}, Nat.card N = p ^ r → IsAbelian N →
      Nat.card Q = 2 ^ a * p ^ s → HasNormalSylowTwo Q →
        gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤ B) :
    gWith (HasAbelianOddKernelWithNormalSylowTwoQuotient p r) (2 ^ a * p ^ (r + s)) ≤
      gWith IsAbelian (p ^ r) *
        (gWith (HasNormalSylowTwoWithNilpotentComplement (p ^ s)) (2 ^ a * p ^ s) * B) := by
  let q := 2 ^ a * p ^ s
  let n := 2 ^ a * p ^ (r + s)
  let R := HasNormalSylowTwoWithNilpotentComplement (p ^ s)
  let F (N G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ R Q ∧
    Nonempty (GroupExtension N G Q)
  have hn : p ^ r * q = n := by
    dsimp [q, n]
    rw [pow_add]
    ac_rfl
  have hC : gWith (HasAbelianOddKernelWithNormalSylowTwoQuotient p r) n ≤
      gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = p ^ r ∧ IsAbelian N ∧ F N E) n := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, K, hK, hKcard, hab, hnormal⟩
    let : K.Normal := hK
    let Q := FiniteGrp.of (G ⧸ K)
    have hQ : Nat.card Q = q := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p ^ r)
      calc
        p ^ r * Nat.card Q = Nat.card G := by
          rw [← hKcard]
          exact K.card_mul_index
        _ = p ^ r * q := hG.trans hn.symm
    exact ⟨hG, FiniteGrp.of K, hKcard, hab, Q, hQ,
      hasNormalSylowTwoWithNilpotentComplement_of_card_two_pow_mul_prime_pow hp hp2 Q hQ hnormal,
      ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩
  refine hC.trans (gWith_by_restricted_kernel_le IsAbelian F (p ^ r) n _ ?_ ?_)
  · rintro N N' E e ⟨Q, hQ, hR, ⟨S⟩⟩
    exact ⟨Q, hQ, hR, ⟨changeKernel e S⟩⟩
  · intro N hN hab
    exact gWith_fixedKernel_by_restricted_quotient_le N R q n B
      (fun Q hQ hR => by simpa only [hN, hQ, hn] using hB N Q hN hab hQ hR.1)

/-- At a prime-power odd part, some nontrivial normal abelian odd kernel
has a quotient with normal Sylow two. -/
def HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let p := b.minFac
  let e := b.factorization p
  p.Prime ∧ p ≠ 2 ∧ b = p ^ e ∧
    ∃ r, 0 < r ∧ r ≤ e ∧ HasAbelianOddKernelWithNormalSylowTwoQuotient p r G

/-- The possible kernel orders are the positive powers of the given prime
up to the whole odd part. -/
theorem hasAbelianOddKernelNormalSylowTwoPrimePowerQuotient_iff
    {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) (G : FiniteGrp.{0}) :
    HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (p ^ e) G ↔
      ∃ r, 0 < r ∧ r ≤ e ∧ HasAbelianOddKernelWithNormalSylowTwoQuotient p r G := by
  simp [HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient, hp.pow_minFac he.ne', hp, hp2]

/-- Summing over the nontrivial kernel orders costs at most the exponent
of the odd prime power. -/
theorem gWith_abelianOddKernel_normalSylowTwoPrimePowerQuotient_le
    {p a e : ℕ} {B : ℝ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hB : ∀ r, 0 < r → r ≤ e →
      (gWith (HasAbelianOddKernelWithNormalSylowTwoQuotient p r) (2 ^ a * p ^ e) : ℝ) ≤ B) :
    (gWith (HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (p ^ e))
      (2 ^ a * p ^ e) : ℝ) ≤ (e : ℝ) * B := by
  let P (i : Fin e) := HasAbelianOddKernelWithNormalSylowTwoQuotient p (i.val + 1)
  let n := 2 ^ a * p ^ e
  have hsum : gWith (HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (p ^ e)) n ≤
      ∑ i : Fin e, gWith (P i) n := by
    apply gWith_le_sum_of_cover
    intro G _ hG
    obtain ⟨r, hr, hre, hK⟩ :=
      (hasAbelianOddKernelNormalSylowTwoPrimePowerQuotient_iff hp hp2 he G).mp hG
    exact ⟨⟨r - 1, by omega⟩, by simpa [P, Nat.sub_add_cancel (by omega : 1 ≤ r)] using hK⟩
  calc
    _ ≤ ∑ i : Fin e, (gWith (P i) n : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _i : Fin e, B := Finset.sum_le_sum fun i _ =>
      hB (i.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
    _ = _ := by simp [nsmul_eq_mul]

end Erdos1160

/-- info: 'Erdos1160.gWith_abelianOddKernel_normalSylowTwoQuotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelianOddKernel_normalSylowTwoQuotient_le

/-- info: 'Erdos1160.gWith_abelianOddKernel_normalSylowTwoPrimePowerQuotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelianOddKernel_normalSylowTwoPrimePowerQuotient_le
