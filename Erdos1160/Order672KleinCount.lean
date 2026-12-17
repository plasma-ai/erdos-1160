module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.OrderOneHundredSixtyEight

import Erdos1160.KleinOddActionBound
import Erdos1160.NormalAbelianHallCount
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SylowCore

/-!
# Extensions with a Klein four kernel at order 672

Conjugate the action of a Sylow two subgroup into a fixed Sylow two of
the kernel automorphism group. The Sylow seven subgroup acts trivially.
-/

@[expose] public section

namespace Erdos1160

private abbrev Klein672 := Multiplicative (ZMod 2 × ZMod 2)

private theorem gWith_order672_fixed_klein_quotient_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 168) :
    gWith (fun G => Nonempty (GroupExtension Klein672 G Q)) 672 ≤ 98304 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  let T : Sylow 7 Q := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 3) (k := 21) hQ (by decide)
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 56) hQ (by decide)).1
  have hT : Nat.card T = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 24) hQ (by decide)).1
  let L : Subgroup Q := ((P : Subgroup Q) ⊔ (R : Subgroup Q)) ⊔ (T : Subgroup Q)
  have hLP : (P : Subgroup Q) ≤ L := le_sup_left.trans le_sup_left
  have hLR : (R : Subgroup Q) ≤ L := le_sup_right.trans le_sup_left
  have hLT : (T : Subgroup Q) ≤ L := le_sup_right
  have h8 : 8 ∣ Nat.card L := by
    rw [← show Nat.card P = 8 from hP]
    exact Subgroup.card_dvd_of_le hLP
  have h3 : 3 ∣ Nat.card L := hR ▸ Subgroup.card_dvd_of_le hLR
  have h7 : 7 ∣ Nat.card L := hT ▸ Subgroup.card_dvd_of_le hLT
  have h168 : 168 ∣ Nat.card L := Nat.lcm_dvd (Nat.lcm_dvd h8 h3) h7
  have hgen : L = ⊤ := L.eq_top_of_card_eq
    (Nat.dvd_antisymm L.card_subgroup_dvd_card (by rw [hQ]; exact h168))
  have hK : Nat.card Klein672 = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  let : Finite (MulAut Klein672) := Finite.of_injective
    (fun e : MulAut Klein672 => (e : Klein672 → Klein672)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut Klein672) ∣ 6 :=
    card_mulAut_prime_square_dvd Nat.prime_two hK
  have hkill (φ : Q →* MulAut Klein672) (x : T) : φ x = 1 := by
    have hd7 : orderOf (φ x) ∣ 7 := by
      apply (orderOf_map_dvd (φ.comp T.toSubgroup.subtype) x).trans
      exact (orderOf_dvd_natCard x).trans (dvd_of_eq hT)
    have hd6 := (orderOf_dvd_natCard (φ x)).trans hAut
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd7 hd6))
  let S : Sylow 2 (MulAut Klein672) := default
  have hS : Nat.card S ≤ 2 := by
    have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_two hK S
    change Nat.card S ∣ (2 : ℕ) ^ (6 : ℕ).factorization 2 at hd
    rw [show (2 : ℕ) ^ (6 : ℕ).factorization 2 = 2 by decide +kernel] at hd
    exact Nat.le_of_dvd (by decide : 0 < 2) hd
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let : Finite (R →* MulAut Klein672) := Finite.of_injective
    (fun f : R →* MulAut Klein672 => (f : R → MulAut Klein672)) DFunLike.coe_injective
  let A : Set (Q →* MulAut Klein672) := {φ | ∀ x : P, φ x ∈ S.toSubgroup}
  let code (φ : A) : (P →* S) × (R →* MulAut Klein672) :=
    ((φ.val.comp P.toSubgroup.subtype).codRestrict S.toSubgroup φ.property,
      φ.val.comp R.toSubgroup.subtype)
  have hcode : Function.Injective code := by
    intro φ ψ h
    have hp : (P : Subgroup Q) ≤ φ.val.eqLocus ψ.val := by
      intro x hx
      have he := DFunLike.congr_fun (congrArg Prod.fst h) (⟨x, hx⟩ : P)
      exact congrArg Subtype.val he
    have hr : (R : Subgroup Q) ≤ φ.val.eqLocus ψ.val := by
      intro x hx
      exact DFunLike.congr_fun (congrArg Prod.snd h) (⟨x, hx⟩ : R)
    have ht : (T : Subgroup Q) ≤ φ.val.eqLocus ψ.val := by
      intro x hx
      exact (hkill φ.val ⟨x, hx⟩).trans (hkill ψ.val ⟨x, hx⟩).symm
    have hl : L ≤ φ.val.eqLocus ψ.val := sup_le (sup_le hp hr) ht
    exact Subtype.ext (MonoidHom.ext fun x => hl (hgen ▸ Subgroup.mem_top x))
  have hPa : Nat.card (P →* S) ≤ 8 :=
    (card_monoidHom_le_pow_rank (P := P) (Q := S)).trans
      ((Nat.pow_le_pow_left hS _).trans
        (Nat.pow_le_pow_right (by decide) (rank_le_of_card_two_pow P (a := 3) hP)))
  have hRa : Nat.card (R →* MulAut Klein672) ≤ 3 :=
    (card_klein_four_actions_of_odd_card_le (H := R) (by rw [hR]; decide)).trans_eq hR
  have hA : Nat.card A ≤ 24 := by
    calc
      _ ≤ Nat.card ((P →* S) × (R →* MulAut Klein672)) := Nat.card_le_card_of_injective code hcode
      _ = Nat.card (P →* S) * Nat.card (R →* MulAut Klein672) := Nat.card_prod _ _
      _ ≤ 24 := Nat.mul_le_mul hPa hRa
  have hcover (φ : Q →* MulAut Klein672) :
      ∃ e : MulAut Klein672, (MulAut.conj e).toMonoidHom.comp φ ∈ A := by
    obtain ⟨ψ, e, hψ⟩ := exists_conj_hom_into_sylow P.isPGroup' S (φ.comp P.toSubgroup.subtype)
    refine ⟨e, fun x => ?_⟩
    have he := DFunLike.congr_fun hψ x
    change (ψ x : MulAut Klein672) = ((MulAut.conj e).toMonoidHom.comp φ) x at he
    rw [← he]
    exact (ψ x).property
  have hcop : (Nat.card Klein672).Coprime P.index := by rw [hK, hPi]; decide
  have hb := gWith_abelian_extension_le_of_action_cover Klein672 Q P.toSubgroup
    (p := 2) (n := 3) hP hcop A (fun _ U => hcover U.quotientAction)
  rw [hK, hQ] at hb
  exact hb.trans (Nat.mul_le_mul_right _ hA)

/-- A normal Klein four subgroup contributes at most 541,851,648 classes at order 672. -/
theorem gWith_order672_normal_klein_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
      Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2))) 672 ≤ 541851648 := by
  let P (Q G : FiniteGrp.{0}) := Nonempty (GroupExtension Klein672 G Q)
  let B (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 168 ∧ P Q G
  have hsub : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
      Nat.card N = 4 ∧ Nonempty (N ≃* Klein672)) 672 ⊆ classesWith B 672 := by
    rintro _ ⟨G, ⟨hG, N, hNn, hN, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNn
    have hQ : Nat.card (G ⧸ N) = 168 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    let U := extensionOfQuotient N (MulEquiv.refl (G ⧸ N))
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, ⟨changeKernel e.symm U⟩⟩, rfl⟩
  have hcount : gWith B 672 ≤ g 168 * 98304 := by
    apply gWith_by_kernel_le P
    · rintro Q Q' G e ⟨U⟩
      exact ⟨changeQuotient e.symm U⟩
    · exact gWith_order672_fixed_klein_quotient_le
  exact (Set.ncard_le_ncard hsub (classesWith_finite B 672)).trans
    (hcount.trans (Nat.mul_le_mul_right 98304 g_one_hundred_sixty_eight_le))

end Erdos1160

/-- info: 'Erdos1160.gWith_order672_normal_klein_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order672_normal_klein_le
