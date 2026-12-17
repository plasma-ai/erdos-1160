module

public import Erdos1160.Order1152SemidirectCoreCount
public import Erdos1160.Order1152SylowCore

import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.RestrictedKernelCount
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Summing the restricted core extension counts
-/

@[expose] public section

namespace Erdos1160

/-- A core quotient with its normal subgroup of order nine. -/
def Order1152CoreExtension (N Q E : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalPrime 3 E ∧
    (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
    (∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 9) ∧
    Nonempty (GroupExtension N E Q)

private theorem order1152_core_quotient_transport (N Q Q' E : FiniteGrp.{0}) (e : Q' ≃* Q) :
    Order1152CoreExtension N Q E → Order1152CoreExtension N Q' E := by
  rintro ⟨hthree, hnine, ⟨H, hHn, hH⟩, ⟨S⟩⟩
  let : H.Normal := hHn
  let L := H.map e.symm.toMonoidHom
  have hLn : L.Normal := Subgroup.Normal.map hHn _ e.symm.surjective
  have hL : Nat.card L = 9 := (Subgroup.card_map_of_injective e.symm.injective).trans hH
  exact ⟨hthree, hnine, ⟨L, hLn, hL⟩, ⟨changeQuotient e.symm S⟩⟩

private theorem hall_nine_core_fixed_quotient_le
    (N Q : FiniteGrp.{0}) {a n b B D C : ℕ}
    (hN : Nat.card N = 2 ^ n) (hQ : Nat.card Q = 2 ^ b * 9) (hn : n + b = a)
    [Fact (Nat.Prime 3)]
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (Order1152CoreExtension N Q) (2 ^ a * 9) ≤ B ^ 2 * D ^ b * C ^ (2 ^ b * b) := by
  classical
  by_cases h : ∃ H : Subgroup Q, H.Normal ∧ Nat.card H = 9
  · obtain ⟨H, hHn, hH⟩ := h
    let : H.Normal := hHn
    have hidx : H.index = 2 ^ b := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
      have he := H.card_mul_index
      rwa [hH, hQ, mul_comm (2 ^ b)] at he
    have hcop : (Nat.card H).Coprime H.index := by
      rw [hH, hidx]
      exact (by decide : Nat.Coprime 9 2).pow_right b
    obtain ⟨T, hT⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hTcard : Nat.card T = 2 ^ b := hT.symm.index_eq_card.symm.trans hidx
    let φ : T →* MulAut H :=
      H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
    let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hT).symm
    have hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 2 ^ a * 9 := by
      rw [Nat.card_congr e.symm.toEquiv, hN, hQ, ← mul_assoc, ← pow_add, hn]
    obtain ⟨J, hJcard, hJ⟩ := Group.rank_spec T
    let z : J → T := Subtype.val
    have hz : Subgroup.closure (Set.range z) = ⊤ := by
      simpa [z] using hJ
    have hCount := hall_nine_semidirect_core_le_of_order_nine_normalizers N H T J φ z hz hN hH
      (IsPGroup.of_card hTcard) hsize hS hR hfixed
    have hJr : Nat.card J = Group.rank T := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hJcard]
    have hJb : Nat.card J ≤ b := hJr.trans_le (rank_le_of_card_two_pow T hTcard)
    have hDpow : D ^ Nat.card J ≤ D ^ b := by
      by_cases hDp : 0 < D
      · exact Nat.pow_le_pow_right hDp hJb
      rw [Nat.eq_zero_of_not_pos hDp]
      by_cases hJ0 : Nat.card J = 0
      · have hT1 : Nat.card T ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr
          (Group.rank_eq_zero_iff.mp (hJr.symm.trans hJ0))
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero <|
          (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
            (show (2 : ℕ) ^ b ≤ 2 ^ 0 from hTcard ▸ hT1)
        rw [hJ0, hb0]
      · rw [zero_pow hJ0]
        exact Nat.zero_le _
    have hCp : 0 < C := by
      by_contra! hc
      rw [Nat.eq_zero_of_le_zero hc, mul_zero] at hfixed
      exact (Nat.two_pow_pos n).not_ge hfixed
    refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans (hCount.trans ?_)
    · rintro _ ⟨E, ⟨hE, hthree, hnine, _, ⟨S⟩⟩, rfl⟩
      exact ⟨E, ⟨hE, hthree, hnine, ⟨changeQuotient e S⟩⟩, rfl⟩
    · rw [hTcard]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hDpow)
        (Nat.pow_le_pow_right hCp (Nat.mul_le_mul_left _ hJb))
  · simp [gWith, Order1152CoreExtension, h]

/-- Core presentations with the indicated restriction on the binary kernel. -/
def Order1152CoreCounted (b : ℕ) (R : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (7 - b) ∧ R N ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 9 ∧ Order1152CoreExtension N Q E

/-- Replace a group in the core case by its kernel and quotient data. -/
theorem order1152_core_case_counted {b : ℕ} {E : FiniteGrp.{0}} (h : Order1152CoreCase b E) :
    Order1152CoreCounted b (fun N => 4 ≤ Group.rank N) E := by
  obtain ⟨hthree, hnine, K, hKn, hK, hr, hQ, H, hHn, hH⟩ := h
  let : K.Normal := hKn
  exact ⟨FiniteGrp.of K, hK, hr, FiniteGrp.of (E ⧸ K), hQ, hthree, hnine,
    ⟨H, hHn, hH⟩, ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩

/-- Core presentations over a Hall subgroup of order nine and a binary quotient. -/
def HallNineCoreCounted (a b : ℕ) (R : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) ∧ R N ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 9 ∧ Order1152CoreExtension N Q E

/-- The core count with normalizer bounds for the order-nine subgroups of each automorphism group. -/
theorem hall_nine_core_counted_le_of_order_nine_normalizers (a b : ℕ) (R : FiniteGrp.{0} → Prop) {B D C : ℕ}
    (hb : b ≤ a) [Fact (Nat.Prime 3)]
    (hS : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) → R N →
      ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (a - b) ≤ 16 * C) :
    gWith (HallNineCoreCounted a b R) (2 ^ a * 9) ≤
      gWith R (2 ^ (a - b)) * (g (2 ^ b * 9) * (B ^ 2 * D ^ b * C ^ (2 ^ b * b))) := by
  apply gWith_by_restricted_kernel_le R
  · rintro N N' E e ⟨Q, hQ, hthree, hnine, hh, ⟨S⟩⟩
    exact ⟨Q, hQ, hthree, hnine, hh, ⟨changeKernel e S⟩⟩
  · intro N hN hn
    exact gWith_by_kernel_le (Order1152CoreExtension N) (2 ^ b * 9) (2 ^ a * 9) _
      (order1152_core_quotient_transport N) (fun Q hQ =>
        hall_nine_core_fixed_quotient_le N Q hN hQ (Nat.sub_add_cancel hb)
          (hS N hN hn) (hR N hN hn) hfixed)

/-- Uniform automorphism and transition bounds for a restricted family of core kernels. -/
theorem hall_nine_core_counted_le (a b : ℕ) (R : FiniteGrp.{0} → Prop) {B D C : ℕ}
    (hb : b ≤ a) [Fact (Nat.Prime 3)]
    (hS : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) → R N →
      ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (a - b) ≤ 16 * C) :
    gWith (HallNineCoreCounted a b R) (2 ^ a * 9) ≤
      gWith R (2 ^ (a - b)) * (g (2 ^ b * 9) * (B ^ 2 * D ^ b * C ^ (2 ^ b * b))) :=
  hall_nine_core_counted_le_of_order_nine_normalizers a b R hb hS
    (fun N hN hn U _ => hR N hN hn U) hfixed

/-- Uniform automorphism and transition bounds for a restricted family of core kernels. -/
theorem order1152_core_counted_le (b : ℕ) (R : FiniteGrp.{0} → Prop) {B D C : ℕ}
    (hb : b ≤ 7) [Fact (Nat.Prime 3)]
    (hS : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (7 - b) → R N →
      ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (7 - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (7 - b) ≤ 16 * C) :
    gWith (Order1152CoreCounted b R) 1152 ≤
      gWith R (2 ^ (7 - b)) * (g (2 ^ b * 9) * (B ^ 2 * D ^ b * C ^ (2 ^ b * b))) :=
  hall_nine_core_counted_le 7 b R hb hS hR hfixed

end Erdos1160

/--
info: 'Erdos1160.hall_nine_core_counted_le_of_order_nine_normalizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hall_nine_core_counted_le_of_order_nine_normalizers
