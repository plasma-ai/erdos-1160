module

public import Erdos1160.AbelianExtensionSylowCount

import Erdos1160.KleinOddActionBound
import Erdos1160.NormalAbelianHallCount
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SylowCore

/-!
# Extensions by Klein four kernels over quotients of odd part twenty-one

Conjugate the action of a Sylow two subgroup into a fixed Sylow two of
the kernel automorphism group. The Sylow seven subgroup acts trivially.
-/

@[expose] public section

namespace Erdos1160

private abbrev KleinTwentyOne := Multiplicative (ZMod 2 × ZMod 2)

/-- Extensions by a Klein four kernel over a quotient of odd part twenty-one
are counted by the Sylow two restrictions and the Sylow three action. -/
theorem gWith_fixed_klein_quotient_odd_twenty_one_le {a : ℕ} (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 2 ^ a * 21) :
    gWith (fun G => Nonempty (GroupExtension (Multiplicative (ZMod 2 × ZMod 2)) G Q))
      (4 * Nat.card Q) ≤ (2 ^ a * 3) * 4 ^ (a + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  let T : Sylow 7 Q := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := a) (k := 21) hQ (by decide)
  have hQ3 : Nat.card Q = 3 ^ 1 * (2 ^ a * 7) := by
    rw [hQ, pow_one, mul_left_comm, show (21 : ℕ) = 3 * 7 from rfl]
  have hQ7 : Nat.card Q = 7 ^ 1 * (2 ^ a * 3) := by
    rw [hQ, pow_one, mul_left_comm, show (21 : ℕ) = 7 * 3 from rfl]
  have hnd3 : ¬ 3 ∣ 2 ^ a * 7 := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with hd | hd
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    · exact (by decide : ¬ 3 ∣ 7) hd
  have hnd7 : ¬ 7 ∣ 2 ^ a * 3 := by
    intro hd
    rcases Nat.prime_seven.dvd_mul.mp hd with hd | hd
    · exact (by decide : ¬ 7 ∣ 2) (Nat.prime_seven.dvd_of_dvd_pow hd)
    · exact (by decide : ¬ 7 ∣ 3) hd
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R hQ3 hnd3).1.trans (pow_one _)
  have hT : Nat.card T = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T hQ7 hnd7).1.trans (pow_one _)
  let L : Subgroup Q := ((P : Subgroup Q) ⊔ (R : Subgroup Q)) ⊔ (T : Subgroup Q)
  have hLP : (P : Subgroup Q) ≤ L := le_sup_left.trans le_sup_left
  have hLR : (R : Subgroup Q) ≤ L := le_sup_right.trans le_sup_left
  have hLT : (T : Subgroup Q) ≤ L := le_sup_right
  have htwo : 2 ^ a ∣ Nat.card L := hP ▸ Subgroup.card_dvd_of_le hLP
  have h3 : 3 ∣ Nat.card L := hR ▸ Subgroup.card_dvd_of_le hLR
  have h7 : 7 ∣ Nat.card L := hT ▸ Subgroup.card_dvd_of_le hLT
  have h21 : 21 ∣ Nat.card L := Nat.lcm_dvd h3 h7
  have hd : 2 ^ a * 21 ∣ Nat.card L :=
    ((by decide : Nat.Coprime 2 21).pow_left a).mul_dvd_of_dvd_of_dvd htwo h21
  have hgen : L = ⊤ := L.eq_top_of_card_eq
    (Nat.dvd_antisymm L.card_subgroup_dvd_card (by rw [hQ]; exact hd))
  have hK : Nat.card KleinTwentyOne = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  let : Finite (MulAut KleinTwentyOne) := Finite.of_injective
    (fun e : MulAut KleinTwentyOne => (e : KleinTwentyOne → KleinTwentyOne)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut KleinTwentyOne) ∣ 6 :=
    card_mulAut_prime_square_dvd Nat.prime_two hK
  have hkill (φ : Q →* MulAut KleinTwentyOne) (x : T) : φ x = 1 := by
    have hd7 : orderOf (φ x) ∣ 7 := by
      apply (orderOf_map_dvd (φ.comp T.toSubgroup.subtype) x).trans
      exact (orderOf_dvd_natCard x).trans (dvd_of_eq hT)
    have hd6 := (orderOf_dvd_natCard (φ x)).trans hAut
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd7 hd6))
  let S : Sylow 2 (MulAut KleinTwentyOne) := default
  have hS : Nat.card S ≤ 2 := by
    have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_two hK S
    change Nat.card S ∣ (2 : ℕ) ^ (6 : ℕ).factorization 2 at hd
    rw [show (2 : ℕ) ^ (6 : ℕ).factorization 2 = 2 by decide +kernel] at hd
    exact Nat.le_of_dvd (by decide : 0 < 2) hd
  let : Finite (P →* S) := Finite.of_injective
    (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let : Finite (R →* MulAut KleinTwentyOne) := Finite.of_injective
    (fun f : R →* MulAut KleinTwentyOne => (f : R → MulAut KleinTwentyOne)) DFunLike.coe_injective
  let A : Set (Q →* MulAut KleinTwentyOne) := {φ | ∀ x : P, φ x ∈ S.toSubgroup}
  let code (φ : A) : (P →* S) × (R →* MulAut KleinTwentyOne) :=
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
  have hPa : Nat.card (P →* S) ≤ 2 ^ a :=
    (card_monoidHom_le_pow_rank (P := P) (Q := S)).trans
      ((Nat.pow_le_pow_left hS _).trans
        (Nat.pow_le_pow_right (by decide) (rank_le_of_card_two_pow P hP)))
  have hRa : Nat.card (R →* MulAut KleinTwentyOne) ≤ 3 :=
    (card_klein_four_actions_of_odd_card_le (H := R) (by rw [hR]; decide)).trans_eq hR
  have hA : Nat.card A ≤ 2 ^ a * 3 := by
    calc
      _ ≤ Nat.card ((P →* S) × (R →* MulAut KleinTwentyOne)) := Nat.card_le_card_of_injective code hcode
      _ = Nat.card (P →* S) * Nat.card (R →* MulAut KleinTwentyOne) := Nat.card_prod _ _
      _ ≤ _ := Nat.mul_le_mul hPa hRa
  have hcover (φ : Q →* MulAut KleinTwentyOne) :
      ∃ e : MulAut KleinTwentyOne, (MulAut.conj e).toMonoidHom.comp φ ∈ A := by
    obtain ⟨ψ, e, hψ⟩ := exists_conj_hom_into_sylow P.isPGroup' S (φ.comp P.toSubgroup.subtype)
    refine ⟨e, fun x => ?_⟩
    have he := DFunLike.congr_fun hψ x
    change (ψ x : MulAut KleinTwentyOne) = ((MulAut.conj e).toMonoidHom.comp φ) x at he
    rw [← he]
    exact (ψ x).property
  have hcop : (Nat.card KleinTwentyOne).Coprime P.index := by rw [hK, hPi]; decide
  have hb := gWith_abelian_extension_le_of_action_cover KleinTwentyOne Q P.toSubgroup
    (p := 2) (n := a) hP hcop A (fun _ U => hcover U.quotientAction)
  rw [hK] at hb
  exact hb.trans (Nat.mul_le_mul_right _ hA)

/-- The fixed quotient of order 168 contributes at most 98,304 classes. -/
theorem gWith_order672_fixed_klein_quotient_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 168) :
    gWith (fun G => Nonempty (GroupExtension (Multiplicative (ZMod 2 × ZMod 2)) G Q))
      672 ≤ 98304 := by
  have h := gWith_fixed_klein_quotient_odd_twenty_one_le (a := 3) Q hQ
  rw [hQ] at h
  exact h.trans (by decide +kernel)

/-- The fixed quotient of order 672 needs at most 96 marked actions and
15 relator defects. -/
theorem gWith_order2688_fixed_klein_quotient_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 672) :
    gWith (fun G => Nonempty (GroupExtension (Multiplicative (ZMod 2 × ZMod 2)) G Q))
      2688 ≤ 96 * 4 ^ 15 := by
  have h := gWith_fixed_klein_quotient_odd_twenty_one_le (a := 5) Q hQ
  rw [hQ] at h
  have hexp : (6 : ℕ).choose 2 = 15 := by decide +kernel
  simpa only [Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, hexp] using h

end Erdos1160

/--
info: 'Erdos1160.gWith_order2688_fixed_klein_quotient_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2688_fixed_klein_quotient_le
