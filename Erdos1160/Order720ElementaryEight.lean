module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.OrderNinety

import Erdos1160.NormalAbelianHallCount
import all Erdos1160.OrderThreeHundredSixtyElementaryEight
import all Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.SylowCore

/-!
# Extensions with an elementary abelian kernel of order eight at order 720

Normalize the Sylow two action and count the unrestricted Sylow three action.
The Sylow five subgroup acts trivially.
-/

@[expose] public section

namespace Erdos1160

private abbrev BinaryEight720 := Multiplicative (Fin 3 → ZMod 2)

private theorem gWith_order720_fixed_elementary_eight_quotient_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 90) :
    gWith (fun G => Nonempty (GroupExtension BinaryEight720 G Q)) 720 ≤ 1806336 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  let T : Sylow 5 Q := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 1) (k := 45) hQ (by decide)
  have hR : Nat.card R = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 10) hQ (by decide)).1
  have hT : Nat.card T = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 18) hQ (by decide)).1
  let L : Subgroup Q := ((P : Subgroup Q) ⊔ (R : Subgroup Q)) ⊔ (T : Subgroup Q)
  have hLP : (P : Subgroup Q) ≤ L := le_sup_left.trans le_sup_left
  have hLR : (R : Subgroup Q) ≤ L := le_sup_right.trans le_sup_left
  have hLT : (T : Subgroup Q) ≤ L := le_sup_right
  have h2 : 2 ∣ Nat.card L := by
    rw [← show Nat.card P = 2 from hP]
    exact Subgroup.card_dvd_of_le hLP
  have h9 : 9 ∣ Nat.card L := hR ▸ Subgroup.card_dvd_of_le hLR
  have h5 : 5 ∣ Nat.card L := hT ▸ Subgroup.card_dvd_of_le hLT
  have h90 : 90 ∣ Nat.card L := Nat.lcm_dvd (Nat.lcm_dvd h2 h9) h5
  have hgen : L = ⊤ := L.eq_top_of_card_eq
    (Nat.dvd_antisymm L.card_subgroup_dvd_card (by rw [hQ]; exact h90))
  have hK : Nat.card BinaryEight720 = 8 := card_elementary_eight
  let : Finite (MulAut BinaryEight720) := Finite.of_injective
    (fun e : MulAut BinaryEight720 => (e : BinaryEight720 → BinaryEight720)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut BinaryEight720) = 168 := card_mulAut_elementary_eight
  have hkill (φ : Q →* MulAut BinaryEight720) (x : T) : φ x = 1 := by
    have hd5 : orderOf (φ x) ∣ 5 := by
      apply (orderOf_map_dvd (φ.comp T.toSubgroup.subtype) x).trans
      exact (orderOf_dvd_natCard x).trans (dvd_of_eq hT)
    have hd168 : orderOf (φ x) ∣ 168 := hAut ▸ orderOf_dvd_natCard (φ x)
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd5 hd168))
  let S : Sylow 2 (MulAut BinaryEight720) := default
  have hS : Nat.card S = 8 := by
    rw [S.card_eq_multiplicity, hAut]
    decide +kernel
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let : Finite (R →* MulAut BinaryEight720) := Finite.of_injective
    (fun f : R →* MulAut BinaryEight720 => (f : R → MulAut BinaryEight720)) DFunLike.coe_injective
  let A : Set (Q →* MulAut BinaryEight720) := {φ | ∀ x : P, φ x ∈ S.toSubgroup}
  let code (φ : A) : (P →* S) × (R →* MulAut BinaryEight720) :=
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
  have hPa : Nat.card (P →* S) ≤ 8 := by
    have h := card_monoidHom_le_pow_rank (P := P) (Q := S)
    rw [hS] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 8)
      (rank_le_of_card_two_pow P (a := 1) hP))
  have hRa : Nat.card (R →* MulAut BinaryEight720) ≤ 168 ^ 2 := by
    have h := card_monoidHom_le_pow_rank (P := R) (Q := MulAut BinaryEight720)
    rw [hAut] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 168)
      (rank_le_of_card_prime_pow R (a := 2) Nat.prime_three hR))
  have hA : Nat.card A ≤ 225792 := by
    calc
      _ ≤ Nat.card ((P →* S) × (R →* MulAut BinaryEight720)) :=
        Nat.card_le_card_of_injective code hcode
      _ = Nat.card (P →* S) * Nat.card (R →* MulAut BinaryEight720) := Nat.card_prod _ _
      _ ≤ 225792 := Nat.mul_le_mul hPa hRa
  have hcover (φ : Q →* MulAut BinaryEight720) :
      ∃ e : MulAut BinaryEight720, (MulAut.conj e).toMonoidHom.comp φ ∈ A := by
    obtain ⟨ψ, e, hψ⟩ := exists_conj_hom_into_sylow P.isPGroup' S (φ.comp P.toSubgroup.subtype)
    refine ⟨e, fun x => ?_⟩
    have he := DFunLike.congr_fun hψ x
    change (ψ x : MulAut BinaryEight720) = ((MulAut.conj e).toMonoidHom.comp φ) x at he
    rw [← he]
    exact (ψ x).property
  have hcop : (Nat.card BinaryEight720).Coprime P.index := by rw [hK, hPi]; decide
  have hb := gWith_abelian_extension_le_of_action_cover BinaryEight720 Q P.toSubgroup
    (p := 2) (n := 1) hP hcop A (fun _ U => hcover U.quotientAction)
  rw [hK, hQ] at hb
  exact hb.trans (Nat.mul_le_mul_right _ hA)

/-- A normal elementary abelian subgroup of order eight contributes at most
162,570,240 classes at order 720. -/
theorem gWith_order720_normal_elementary_eight_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
      Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 2))) 720 ≤ 162570240 := by
  let P (Q G : FiniteGrp.{0}) := Nonempty (GroupExtension BinaryEight720 G Q)
  let B (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 90 ∧ P Q G
  have hsub : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
      Nonempty (N ≃* BinaryEight720)) 720 ⊆ classesWith B 720 := by
    rintro _ ⟨G, ⟨hG, N, hNn, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNn
    have hN : Nat.card N = 8 := (Nat.card_congr e.toEquiv).trans card_elementary_eight
    have hQ : Nat.card (G ⧸ N) = 90 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    let U := extensionOfQuotient N (MulEquiv.refl (G ⧸ N))
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, ⟨changeKernel e.symm U⟩⟩, rfl⟩
  have hcount : gWith B 720 ≤ g 90 * 1806336 := by
    apply gWith_by_kernel_le P
    · rintro Q Q' G e ⟨U⟩
      exact ⟨changeQuotient e.symm U⟩
    · exact gWith_order720_fixed_elementary_eight_quotient_le
  exact (Set.ncard_le_ncard hsub (classesWith_finite B 720)).trans
    (hcount.trans (Nat.mul_le_mul_right 1806336 g_ninety_le_ninety))

end Erdos1160

/--
info: 'Erdos1160.gWith_order720_normal_elementary_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order720_normal_elementary_eight_le
