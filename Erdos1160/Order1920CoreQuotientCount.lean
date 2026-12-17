module

public import Erdos1160.Order1920SemidirectCoreCount
public import Erdos1160.SolvableOddCoreQuotient

import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.PrimePowerSylowAutBound
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Summing the binary core extensions at order 1920
-/

@[expose] public section

namespace Erdos1160

/-- An order-1920 core extension with no normal odd prime subgroup. -/
def Order1920CoreExtension (N Q E : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
    (∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 15) ∧ Nonempty (GroupExtension N E Q)

/-- A binary kernel and its core quotient of order 15 times a power of two. -/
def Order1920MixedCore (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (7 - b) ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧ Order1920CoreExtension N Q E

private theorem card_normalizerSylowTwo_le_choose_two_of_binary_order {N : Type}
    [Group N] [Finite N] {n : ℕ} (hN : Nat.card N = 2 ^ n) (U : Subgroup (MulAut N)) :
    Nat.card (normalizerSylowTwo U) ≤ 2 ^ n.choose 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  obtain ⟨S, hS⟩ := (isPGroup_normalizerSylowTwo U).exists_le_sylow
  exact (Subgroup.card_le_of_le hS).trans (card_sylow_mulAut_prime_pow_le_choose_two hN S)

private theorem order1920_core_quotient_transport (N Q Q' E : FiniteGrp.{0}) (e : Q' ≃* Q) :
    Order1920CoreExtension N Q E → Order1920CoreExtension N Q' E := by
  rintro ⟨hthree, hfive, ⟨H, hHn, hH⟩, ⟨S⟩⟩
  let L := H.map e.symm.toMonoidHom
  have hLn : L.Normal := Subgroup.Normal.map hHn _ e.symm.surjective
  have hL : Nat.card L = 15 := (Subgroup.card_map_of_injective e.symm.injective).trans hH
  exact ⟨hthree, hfive, ⟨L, hLn, hL⟩, ⟨changeQuotient e.symm S⟩⟩

private theorem order1920_core_fixed_quotient_le
    (N Q : FiniteGrp.{0}) {n b C : ℕ}
    (hN : Nat.card N = 2 ^ n) (hQ : Nat.card Q = 2 ^ b * 15) (hn : n + b = 7)
    (hn₁ : 4 ≤ n) (hn₂ : n ≤ 6) (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (Order1920CoreExtension N Q) 1920 ≤
      (if n ≤ 5 then 45 else 405) * (2 ^ n.choose 2) ^ b * C ^ (2 ^ b * b) := by
  classical
  by_cases h : ∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 15
  · obtain ⟨H, hHn, hH⟩ := h
    let : H.Normal := hHn
    have hidx : H.index = 2 ^ b := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 15)
      have he := H.card_mul_index
      rwa [hH, hQ, mul_comm (2 ^ b)] at he
    have hcop : (Nat.card H).Coprime H.index := by
      rw [hH, hidx]
      exact (by decide : Nat.Coprime 15 2).pow_right b
    obtain ⟨T, hT⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hTcard : Nat.card T = 2 ^ b := hT.symm.index_eq_card.symm.trans hidx
    let φ : T →* MulAut H :=
      H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
    let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hT).symm
    have hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 1920 := by
      rw [Nat.card_congr e.symm.toEquiv, hN, hQ, ← mul_assoc, ← pow_add, hn]
      decide
    obtain ⟨J, hJcard, hJ⟩ := Group.rank_spec T
    let z : J → T := Subtype.val
    have hz : Subgroup.closure (Set.range z) = ⊤ := by simpa [z] using hJ
    have hCount := order1920_semidirect_core_le N H T J φ z hz hN hn₁ hn₂ hH
      (IsPGroup.of_card hTcard) hsize (card_normalizerSylowTwo_le_choose_two_of_binary_order hN)
      hfixed
    have hJb : Nat.card J ≤ b := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hJcard]
      exact rank_le_of_card_two_pow T hTcard
    have hCp : 0 < C := by
      by_contra! hc
      rw [Nat.eq_zero_of_le_zero hc, mul_zero] at hfixed
      exact (Nat.two_pow_pos n).not_ge hfixed
    refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans (hCount.trans ?_)
    · rintro _ ⟨E, ⟨hE, hthree, hfive, _, ⟨S⟩⟩, rfl⟩
      exact ⟨E, ⟨hE, hthree, hfive, ⟨changeQuotient e S⟩⟩, rfl⟩
    · rw [hTcard]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hJb))
        (Nat.pow_le_pow_right hCp (Nat.mul_le_mul_left _ hJb))
  · simp [gWith, Order1920CoreExtension, h]

/-- Bound a fixed quotient exponent by the kernel and quotient class counts. -/
theorem order1920_mixed_core_le (b : ℕ) {C : ℕ} (hb₁ : 1 ≤ b) (hb₂ : b ≤ 3)
    (hfixed : 2 ^ (7 - b) ≤ 16 * C) :
    gWith (Order1920MixedCore b) 1920 ≤ g (2 ^ (7 - b)) *
      (g (2 ^ b * 15) *
        ((if 7 - b ≤ 5 then 45 else 405) * (2 ^ (7 - b).choose 2) ^ b * C ^ (2 ^ b * b))) := by
  apply gWith_by_kernel_le
    (P := fun N E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧ Order1920CoreExtension N Q E)
  · rintro N N' E e ⟨Q, hQ, hthree, hfive, hH, ⟨S⟩⟩
    exact ⟨Q, hQ, hthree, hfive, hH, ⟨changeKernel e S⟩⟩
  · intro N hN
    exact gWith_by_kernel_le (Order1920CoreExtension N) (2 ^ b * 15) 1920 _
      (order1920_core_quotient_transport N) (fun Q hQ =>
        order1920_core_fixed_quotient_le N Q hN hQ (by omega)
          (by omega) (by omega) hfixed)

end Erdos1160

/-- info: 'Erdos1160.order1920_mixed_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1920_mixed_core_le
