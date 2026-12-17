module

public import Erdos1160.NormalSylowTwoNilpotentComplementCount
public import Erdos1160.OddExtensionFibers
import all Erdos1160.RestrictedQuotientExtensionCount

/-!
# Counting elementary abelian odd kernels with a normal Sylow two quotient
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A uniform fixed-kernel, fixed-quotient bound can be summed over only the
quotient isomorphism classes in the specified family. -/
theorem gWith_fixedKernel_by_restricted_quotient_le (N : Type) [Group N]
    (R : FiniteGrp.{0} → Prop) (q n B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = q → R Q →
      gWith (fun E => Nonempty (GroupExtension N E Q)) n ≤ B) :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ R Q ∧
      Nonempty (GroupExtension N E Q)) n ≤ gWith R q * B := by
  apply gWith_by_restricted_kernel_le R
  · rintro Q Q' E e ⟨S⟩
    exact ⟨changeQuotient e.symm S⟩
  · exact hB

/-- A group has an elementary abelian subgroup of the indicated rank
that is normal and has a quotient with normal Sylow two. -/
def HasElementaryOddKernelWithNormalSylowTwoQuotient (p r : ℕ) (G : FiniteGrp.{0}) :
    Prop :=
  ∃ K : Subgroup G, ∃ _ : K.Normal,
    Nonempty (ElementaryAbelianCoordinates p r ≃* K) ∧
      HasNormalSylowTwo (FiniteGrp.of (G ⧸ K))

/-- In the biprimary order, normality of Sylow two already gives a
nilpotent odd complement, namely any Sylow subgroup at the odd prime. -/
theorem hasNormalSylowTwoWithNilpotentComplement_of_card_two_pow_mul_prime_pow
    {p a s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 2 ^ a * p ^ s) (hN : HasNormalSylowTwo Q) :
    HasNormalSylowTwoWithNilpotentComplement (p ^ s) Q := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p Q := Classical.choice inferInstance
  have hnd : ¬ p ∣ 2 ^ a := fun hd =>
    hp2 (((Nat.dvd_prime Nat.prime_two).1 (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  have hQ' : Nat.card Q = p ^ s * 2 ^ a := hQ.trans (Nat.mul_comm _ _)
  have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P hQ' hnd).1
  exact ⟨hN, P.toSubgroup, hcard, P.isPGroup'.isNilpotent⟩

/-- The number of groups with a normal elementary abelian odd kernel and
normal Sylow two in its quotient is bounded by the product of the quotient
count and the fixed-quotient extension bound. -/
theorem gWith_elementaryOddKernel_normalSylowTwoQuotient_le {p a r s B : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ a * p ^ s → HasNormalSylowTwo Q →
      gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
        (p ^ r * Nat.card Q) ≤ B) :
    gWith (HasElementaryOddKernelWithNormalSylowTwoQuotient p r) (2 ^ a * p ^ (r + s)) ≤
      gWith (HasNormalSylowTwoWithNilpotentComplement (p ^ s)) (2 ^ a * p ^ s) * B := by
  let N := ElementaryAbelianCoordinates p r
  let q := 2 ^ a * p ^ s
  let n := 2 ^ a * p ^ (r + s)
  let R := HasNormalSylowTwoWithNilpotentComplement (p ^ s)
  let F (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ R Q ∧
    Nonempty (GroupExtension N G Q)
  have hn : p ^ r * q = n := by
    dsimp [q, n]
    rw [pow_add]
    ac_rfl
  have hC : gWith (HasElementaryOddKernelWithNormalSylowTwoQuotient p r) n ≤ gWith F n := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, K, hK, ⟨e⟩, hnormal⟩
    let : K.Normal := hK
    let Q := FiniteGrp.of (G ⧸ K)
    have hKcard : Nat.card K = p ^ r := by
      rw [← Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hQ : Nat.card Q = q := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p ^ r)
      calc
        p ^ r * Nat.card Q = Nat.card G := by
          rw [← hKcard]
          exact K.card_mul_index
        _ = p ^ r * q := hG.trans hn.symm
    exact ⟨hG, Q, hQ,
      hasNormalSylowTwoWithNilpotentComplement_of_card_two_pow_mul_prime_pow hp hp2 Q hQ hnormal,
      ⟨changeKernel e (extensionOfQuotient K (MulEquiv.refl _))⟩⟩
  exact hC.trans (gWith_fixedKernel_by_restricted_quotient_le N R q n B
    (fun Q hQ hR => by simpa only [hQ, hn] using hB Q hQ hR.1))

end Erdos1160

/-- info: 'Erdos1160.gWith_elementaryOddKernel_normalSylowTwoQuotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementaryOddKernel_normalSylowTwoQuotient_le
