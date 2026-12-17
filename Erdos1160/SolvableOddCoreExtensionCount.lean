module

public import Erdos1160.SemidirectOddActionCover
public import Erdos1160.RestrictedQuotientExtensionCount
public import Erdos1160.SolvableOddCoreGenerators
public import Erdos1160.SolvableOddCoreWeight
import Mathlib.Tactic.Ring

/-!
# Extension weights for solvable odd-nine and odd-fifteen core quotients
-/

@[expose] public section

namespace Erdos1160

/-- Odd actions can be conjugated into an image-stable family of bounded size. -/
def SmallOddActionCover : Prop :=
  ∀ (N H : Type) [Group N] [Finite N] [Group H] [Finite H] {n q : ℕ},
    (q = 9 ∨ q = 15) → Nat.card N = 2 ^ n → Nat.card H = q → IsMulCommutative H →
    ∃ A : (H →* MulAut N) → Prop, Nat.card {f // A f} ≤ 2 ^ (4 * n + 8) ∧
      (∀ (f f' : H →* MulAut N), f.range = f'.range → A f → A f') ∧
      ∀ f : H →* MulAut N, ∃ e : MulAut N, A ((MulAut.conj e).toMonoidHom.comp f)

/-- The fixed-quotient count for a solvable core-free group follows from
the odd action cover. -/
theorem gWith_extensionOfKernelOrder_smallOdd_coreFree_le (hcover : SmallOddActionCover)
    (Q : FiniteGrp.{0}) [Group.IsSolvable Q] {b q n : ℕ} (hq : q = 9 ∨ q = 15)
    (hQ : Nat.card Q = 2 ^ b * q)
    (hcore : ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥) :
    gWith (ExtensionOfKernelOrder (2 ^ n) Q) (2 ^ n * (2 ^ b * q)) ≤
      g (2 ^ n) * 2 ^ (solvableOddCoreWeight b n + 8) := by
  obtain ⟨H, hHnormal, hH, hHabelian, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen hq hQ hcore
  let : H.Normal := hHnormal
  let T : Sylow 2 Q := default
  have hqodd : ¬ 2 ∣ q := by rcases hq with rfl | rfl <;> decide
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hQ hqodd).1
  have hcop : (2 ^ b).Coprime q := ((Nat.prime_two.coprime_iff_not_dvd.mpr hqodd).pow_left b)
  have hcomp : (T : Subgroup Q).IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [hT, hH, hQ]) (by rw [hT, hH]; exact hcop)
  let φ : T →* MulAut H := H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : H ⋊[φ] T ≃* Q := SemidirectProduct.mulEquivSubgroup hcomp.symm
  obtain ⟨z, hz⟩ := exists_generators_sylow_two_of_solvable_odd_nine_or_fifteen T hq hQ hcore
  have hQ' : Nat.card (H ⋊[φ] T) = 2 ^ b * q := (Nat.card_congr e.toEquiv).trans hQ
  rw [gWith_extensionOfKernelOrder_mulEquiv e.symm, ← hQ']
  apply gWith_by_kernel_le (P := fun N E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
  · rintro N N' E eN ⟨S⟩
    exact ⟨changeKernel eN S⟩
  · intro N hN
    obtain ⟨A, hA, hstable, hAction⟩ := hcover N H hq hN hH hHabelian
    have he := gWith_semidirect_extension_le_of_odd_action_cover N H T (Fin (min b 2))
      φ T.isPGroup' z hz hN hq hH A hA hstable hAction
    rw [hN, hT, Nat.card_fin, ← pow_add] at he
    convert he using 2
    unfold solvableOddCoreWeight
    ring

end Erdos1160

/-- info: 'Erdos1160.gWith_extensionOfKernelOrder_smallOdd_coreFree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extensionOfKernelOrder_smallOdd_coreFree_le
