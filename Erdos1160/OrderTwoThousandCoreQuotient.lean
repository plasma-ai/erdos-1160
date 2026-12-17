module

public import Erdos1160.OrderTwoThousandSylow
public import Erdos1160.OrderSixteenPrimeActions

import all Erdos1160.OrderTwoThousandSylow
import Mathlib.GroupTheory.Transfer

/-!
# The faithful Sylow quotient at order two thousand
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Subgroup
open scoped IsMulCommutative

/-- The normal complement in the core quotient has a faithful conjugation
action of its self-normalizing Sylow subgroup of order five. -/
theorem order_two_thousand_nonnormal_five_core_quotient {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (P : Sylow 5 G) (hG : Nat.card G = 2000)
    (hcount : Nat.card (Sylow 5 G) = 16) :
    let C := (P : Subgroup G).normalCore
    let Q := G ⧸ C
    let R := P.mapSurjective (QuotientGroup.mk'_surjective C)
    ∃ T : Subgroup Q, T.Normal ∧ T.IsComplement' (R : Subgroup Q) ∧
      Nat.card T = 16 ∧ Nat.card R = 5 ∧ Nat.card C = 25 ∧
      ∀ r ∈ (R : Subgroup Q), (∀ t ∈ T, Commute r t) → r = 1 := by
  dsimp only
  let C := (P : Subgroup G).normalCore
  let Q := G ⧸ C
  let q := QuotientGroup.mk' C
  let hq := QuotientGroup.mk'_surjective C
  let R := P.mapSurjective hq
  obtain ⟨hP, hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul (a := 3) (k := 16) P hG (by decide)
  have hNindex : (normalizer (P : Set G)).index = 16 := P.card_eq_index_normalizer.symm.trans hcount
  have hNP : (P : Subgroup G) = normalizer (P : Set G) := by
    refine eq_of_le_of_card_ge le_normalizer ?_
    have h := (normalizer (P : Set G)).card_mul_index
    rw [hNindex, hG] at h
    rw [hP]
    omega
  have hker : q.ker = C := QuotientGroup.ker_mk' C
  have hpre : (R : Subgroup Q).comap q = P := by
    change ((P : Subgroup G).map q).comap q = P
    apply comap_map_eq_self
    rw [hker]
    exact (P : Subgroup G).normalCore_le
  have hRindex : R.index = 16 := by
    rw [← (R : Subgroup Q).index_comap_of_surjective hq, hpre]
    exact hI
  have hNR : normalizer (R : Set Q) = (R : Subgroup Q) := by
    apply comap_injective hq
    change (normalizer ((R : Subgroup Q) : Set Q)).comap q = (R : Subgroup Q).comap q
    rw [comap_normalizer_eq_of_surjective (R : Subgroup Q) (show Function.Surjective q from hq),
      hpre]
    exact hNP.symm
  have hRcore : (R : Subgroup Q).normalCore = ⊥ := by
    apply comap_injective hq
    change (R : Subgroup Q).normalCore.comap q = q.ker
    apply le_antisymm
    · rw [hker]
      apply normal_le_normalCore.mpr
      exact ((comap_mono (R : Subgroup Q).normalCore_le).trans_eq hpre)
    · intro x hx
      change q x ∈ (R : Subgroup Q).normalCore
      rw [MonoidHom.mem_ker.mp hx]
      exact one_mem _
  have hRcomm (x y : R) : x * y = y * x := by
    let A := Q ⧸ (R : Subgroup Q)
    have hA : Nat.card A ≤ 16 := ((R : Subgroup Q).index_eq_card.symm.trans hRindex).le
    have hi : Function.Injective (MulAction.toPermHom Q A) := by
      rw [← MonoidHom.ker_eq_bot_iff, ← (R : Subgroup Q).normalCore_eq_ker]
      exact hRcore
    apply Subtype.ext
    apply hi
    ext a
    exact commute_of_small_five_group_action R.isPGroup' hA x y a
  have hcR : normalizer R ≤ centralizer (R : Set Q) := by
    rw [hNR]
    intro x hx
    exact mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (hRcomm (⟨y, hy⟩ : R) ⟨x, hx⟩)
  let T := (MonoidHom.transferSylow R hcR).ker
  have hcomp : T.IsComplement' (R : Subgroup Q) := MonoidHom.ker_transferSylow_isComplement' R hcR
  have hT : Nat.card T = 16 := hcomp.index_eq_card.symm.trans hRindex
  let D := centralizer (T : Set Q) ⊓ (R : Subgroup Q)
  have hTD : T ≤ normalizer (D : Set Q) := by
    apply (centralizer_le_normalizer (D : Set Q)).trans'
    intro t ht
    apply mem_centralizer_iff.mpr
    intro d hd
    exact (mem_centralizer_iff.mp hd.1 t ht).symm
  have hRD : (R : Subgroup Q) ≤ normalizer (D : Set Q) :=
    (le_inf le_normalizer_of_normal (R : Subgroup Q).le_normalizer).trans inf_normalizer_le_normalizer_inf
  have hDnorm : D.Normal := normalizer_eq_top_iff.mp
    (top_le_iff.mp (hcomp.sup_eq_top ▸ sup_le hTD hRD))
  have hD : D = ⊥ := by
    let : D.Normal := hDnorm
    exact le_bot_iff.mp ((normal_le_normalCore.mpr inf_le_right).trans_eq hRcore)
  have hfaith (r : Q) (hr : r ∈ (R : Subgroup Q)) (ht : ∀ t ∈ T, Commute r t) : r = 1 := by
    have h : r ∈ D := ⟨mem_centralizer_iff.mpr fun t ht' => (ht t ht').symm.eq, hr⟩
    exact mem_bot.mp (hD ▸ h)
  let f : R →* MulAut T := MulAut.conjNormal.comp (R : Subgroup Q).subtype
  have hf : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply le_bot_iff.mp
    intro r hr
    apply mem_bot.mpr
    apply Subtype.ext
    apply hfaith (r : Q) r.2
    intro t ht
    have he := congrArg (fun a : MulAut T => ((a ⟨t, ht⟩ : T) : Q)) (MonoidHom.mem_ker.mp hr)
    change (r : Q) * t * (r : Q)⁻¹ = t at he
    exact (mul_inv_eq_iff_eq_mul.mp he : (r : Q) * t = t * r)
  obtain ⟨b, hb⟩ := R.isPGroup'.exists_card_eq
  have hb₁ : b ≤ 1 := by
    by_contra! h
    exact twenty_five_not_dvd_card_mulAut_order_sixteen hT
      ((hb.symm ▸ pow_dvd_pow 5 (show 2 ≤ b by omega)).trans (card_dvd_of_injective f hf))
  have hb₀ : b ≠ 0 := by
    rintro rfl
    have he : (R : Subgroup Q) = ⊥ := (R : Subgroup Q).eq_bot_of_card_eq hb
    have hn : normalizer ((⊥ : Subgroup Q) : Set Q) = ⊤ := normalizer_eq_top ⊥
    have hn' : normalizer (R : Set Q) = ⊤ := by
      change normalizer ((R : Subgroup Q) : Set Q) = ⊤
      rw [he]
      exact hn
    have ht : (R : Subgroup Q) = ⊤ := hNR.symm.trans hn'
    rw [show R.index = (R : Subgroup Q).index from rfl, ht, index_top] at hRindex
    contradiction
  have hR : Nat.card R = 5 := hb.trans (by rw [show b = 1 by omega, pow_one])
  have hQ : Nat.card Q = 80 := by
    rw [← (R : Subgroup Q).card_mul_index, hR, hRindex]
  have hC : Nat.card C = 25 := by
    have he := C.card_mul_index
    rw [C.index_eq_card, hQ, hG] at he
    omega
  exact ⟨T, inferInstance, hcomp, hT, hR, hC, hfaith⟩

end Erdos1160

/-- info: 'Erdos1160.order_two_thousand_nonnormal_five_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_two_thousand_nonnormal_five_core_quotient
