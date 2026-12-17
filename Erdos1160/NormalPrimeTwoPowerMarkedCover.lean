module

public import Erdos1160.NormalPrime
public import Mathlib.GroupTheory.Sylow
import all Erdos1160.NormalPrimeEightMarkedCover
import Erdos1160.OrderOneHundredEightActions
import Erdos1160.SylowCore

/-!
# Marked binary prime-power complements of a normal prime subgroup
-/

@[expose] public section

namespace Erdos1160

/-- A marked model for every binary prime-power complement and its character
bounds the normal prime family by the size of the marked list. -/
theorem normal_prime_two_power_classes_le_of_marked_cover {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (S : Sylow 2 (MulAut (CyclicPrime p))) {T I : Type} [Group T] [Finite I] (u : S ≃* T)
    (M : I → FiniteGrp.{0}) (mark : ∀ j, M j →* T)
    (hcover : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 2 ^ a → ∀ χ : P →* T,
      ∃ j, ∃ e : P ≃* M j, ∀ x, mark j (e x) = χ x) :
    gWith (HasNormalPrime p) (p * 2 ^ a) ≤ Nat.card I := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (CyclicPrime p) := Nat.finite_of_card_ne_zero (by rw [cyclic_prime_card]; exact hp.ne_zero)
  have hpOdd : ¬ 2 ∣ p := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hcop : Nat.Coprime p (2 ^ a) := (hp.coprime_iff_not_dvd.mpr
    (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))).pow_right a
  let act (i : I) := S.toSubgroup.subtype.comp (u.symm.toMonoidHom.comp (mark i))
  let (P : Type) [Group P] [Finite P] (φ : P →* MulAut (CyclicPrime p)) :
      Finite (CyclicPrime p ⋊[φ] P) := Finite.of_equiv (CyclicPrime p × P) SemidirectProduct.equivProd.symm
  let code (i : I) := cls (FiniteGrp.of (CyclicPrime p ⋊[act i] (M i)))
  have hSub : classesWith (HasNormalPrime p) (p * 2 ^ a) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    let P : Sylow 2 G := Classical.choice inferInstance
    have hP : Nat.card P = 2 ^ a := (sylow_card_index_of_card_eq_prime_pow_mul P (a := a)
      (hG.trans (Nat.mul_comm p (2 ^ a))) hpOdd).1
    have hComp : N.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; exact hcop)
    let eN : N ≃* CyclicPrime p := mulEquivOfPrimeCardEq hN (cyclic_prime_card p)
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion
      (show (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) from N.normalizer_eq_top ▸ le_top))
    let φ' := (MulAut.congr eN).toMonoidHom.comp (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
    let f := (SemidirectProduct.mulEquivSubgroup hComp).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
    obtain ⟨ψ, ⟨v⟩⟩ := semidirect_has_sylow_action (IsPGroup.of_card (p := 2) (n := a) hP) S φ'
    obtain ⟨j, e, he⟩ := hcover P hP (u.toMonoidHom.comp ψ)
    have hAct (x : P) : act j (e x) = S.toSubgroup.subtype (ψ x) := by
      have hx : u.symm (mark j (e x)) = ψ x := u.injective (by
        rw [u.apply_symm_apply]
        exact he x)
      exact congrArg S.toSubgroup.subtype hx
    let w := SemidirectProduct.congr (φ₁ := S.toSubgroup.subtype.comp ψ) (φ₂ := act j)
      (MulEquiv.refl (CyclicPrime p)) e fun x => by
        rw [MonoidHom.comp_apply, hAct]
        exact MulEquiv.ext fun _ => rfl
    exact ⟨j, (cls_eq_iff _ _).2 ⟨(f.trans (v.trans w)).symm⟩⟩
  calc
    gWith (HasNormalPrime p) (p * 2 ^ a) ≤ (Set.range code).ncard := Set.ncard_le_ncard hSub (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective


end Erdos1160

/--
info: 'Erdos1160.normal_prime_two_power_classes_le_of_marked_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_prime_two_power_classes_le_of_marked_cover
