module

public import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.OrderOneHundredFortySeven
import Erdos1160.PrimeActionConjugacy
import Erdos1160.PrimeSubgroupCount

/-!
# Groups of order 147

An action by a complement of order three is determined up to the choices
of a subgroup of order three in a fixed Sylow automorphism subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Each of the two kernel types gives at most five semidirect-product classes. -/
theorem g_one_hundred_forty_seven_le_ten : g 147 ≤ 10 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P (N E : FiniteGrp.{0}) :=
    ∃ φ : Three →* MulAut N, Nonempty (E ≃* N ⋊[φ] Three)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 147} ⊆
      classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 49 ∧ P N E) 147 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, split_three_of_card_prime_sq_mul_three Nat.prime_seven (by decide) hG⟩, rfl⟩
  have htransport (N N' E : FiniteGrp.{0}) (e : N' ≃* N) (h : P N E) : P N' E := by
    obtain ⟨φ, ⟨u⟩⟩ := h
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl Three))⟩⟩
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 49) : gWith (P N) 147 ≤ 5 := by
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_seven hN S
    have hpart : (3 : ℕ) ^ ((7 ^ 2 - 1) * (7 ^ 2 - 7)).factorization 3 = 9 := by
      decide +kernel
    have hd9 : Nat.card S ∣ 9 := hpart ▸ hd
    have hsize : Nat.card S ≤ 9 := Nat.le_of_dvd (by decide) hd9
    let I := {H : Subgroup S.toSubgroup // Nat.card H = 3}
    have hI : Nat.card (Option I) ≤ 5 := by
      have h := three_subgroups_card_bound (G := S.toSubgroup)
      rw [Finite.card_option]
      change 2 * Nat.card I + 1 ≤ Nat.card S at h
      omega
    obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow
      (show Nat.card Three = 3 by simp [Three]) S
    let : Finite (Subgroup S.toSubgroup) :=
      Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
        SetLike.coe_injective
    let (i : Option I) : Finite (N ⋊[ψ i] Three) :=
      Finite.of_equiv (N × Three) SemidirectProduct.equivProd.symm
    let model (i : Option I) := cls (FiniteGrp.of (N ⋊[ψ i] Three))
    have hmodels : classesWith (P N) 147 ⊆ Set.range model := by
      rintro _ ⟨G, ⟨_, φ, ⟨e⟩⟩, rfl⟩
      obtain ⟨i, ⟨u⟩⟩ := hψ φ
      exact ⟨i, ((cls_eq_iff G _).mpr ⟨e.trans u⟩).symm⟩
    exact (Set.ncard_le_ncard hmodels (Set.finite_range _)).trans
      ((Finite.card_range_le _).trans hI)
  have h := (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (gWith_by_kernel_le P 49 147 5 htransport hfixed)
  change g 147 ≤ g 49 * 5 at h
  rwa [show g 49 = 2 from g_prime_sq Nat.prime_seven] at h

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_forty_seven_le_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_forty_seven_le_ten
