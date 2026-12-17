module

public import Erdos1160.NormalPrime
public import Mathlib.GroupTheory.Sylow
import Erdos1160.OrderOneHundredEightActions
import Erdos1160.SylowCore
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Marked order-eight complements of a normal prime subgroup

Every action by a group of order eight is represented inside one Sylow
subgroup of the prime kernel's automorphism group. A marked complement
and the corresponding action determine the split extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem cyclic_prime_card (p : ℕ) : Nat.card (CyclicPrime p) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The Sylow two subgroup of the automorphism group of a cyclic prime
kernel is cyclic of the two-primary order of the totient. -/
theorem nonempty_sylow_two_cyclicPrime_mulEquiv {p a m : ℕ} (hp : p.Prime)
    (S : Sylow 2 (MulAut (CyclicPrime p))) (hTotient : p.totient = 2 ^ a * m) (hm : ¬ 2 ∣ m) :
    Nonempty (S ≃* Multiplicative (ZMod (2 ^ a))) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (CyclicPrime p) := Nat.finite_of_card_ne_zero (by rw [cyclic_prime_card]; exact hp.ne_zero)
  let : Finite (MulAut (CyclicPrime p)) := Finite.of_injective
    (fun e : MulAut (CyclicPrime p) => (e : CyclicPrime p → CyclicPrime p)) DFunLike.coe_injective
  have hUnits : IsCyclic (ZMod (Nat.card (CyclicPrime p)))ˣ := by
    rw [cyclic_prime_card]
    exact ZMod.isCyclic_units_prime hp
  let : IsCyclic (MulAut (CyclicPrime p)) := (IsCyclic.mulAutMulEquiv (CyclicPrime p)).isCyclic.mpr hUnits
  let : IsCyclic S := isCyclic_of_injective S.toSubgroup.subtype Subtype.val_injective
  have hAut : Nat.card (MulAut (CyclicPrime p)) = 2 ^ a * m := by
    rw [IsCyclic.card_mulAut, cyclic_prime_card, hTotient]
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul S hAut hm).1
  exact ⟨mulEquivOfCyclicCardEq (hS.trans (cyclic_prime_card (2 ^ a)).symm)⟩

/-- A marked model for every order-eight complement and its character
bounds the normal prime family by the size of the marked list. -/
theorem normal_prime_eight_classes_le_of_marked_cover {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (S : Sylow 2 (MulAut (CyclicPrime p))) {T I : Type} [Group T] [Finite I] (u : S ≃* T)
    (M : I → FiniteGrp.{0}) (mark : ∀ j, M j →* T)
    (hcover : ∀ (P : Type) [Group P] [Finite P], Nat.card P = 8 → ∀ χ : P →* T,
      ∃ j, ∃ e : P ≃* M j, ∀ x, mark j (e x) = χ x) :
    gWith (HasNormalPrime p) (p * 8) ≤ Nat.card I := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (CyclicPrime p) := Nat.finite_of_card_ne_zero (by rw [cyclic_prime_card]; exact hp.ne_zero)
  have hpOdd : ¬ 2 ∣ p := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hcop : Nat.Coprime p 8 := (hp.coprime_iff_not_dvd.mpr
    (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))).pow_right 3
  let act (i : I) := S.toSubgroup.subtype.comp (u.symm.toMonoidHom.comp (mark i))
  let (P : Type) [Group P] [Finite P] (φ : P →* MulAut (CyclicPrime p)) :
      Finite (CyclicPrime p ⋊[φ] P) := Finite.of_equiv (CyclicPrime p × P) SemidirectProduct.equivProd.symm
  let code (i : I) := cls (FiniteGrp.of (CyclicPrime p ⋊[act i] (M i)))
  have hSub : classesWith (HasNormalPrime p) (p * 8) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    let P : Sylow 2 G := Classical.choice inferInstance
    have hP : Nat.card P = 8 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3)
      (hG.trans (Nat.mul_comm p 8)) hpOdd).1
    have hComp : N.IsComplement' (P : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hP, hG]) (by rw [hN, hP]; exact hcop)
    let eN : N ≃* CyclicPrime p := mulEquivOfPrimeCardEq hN (cyclic_prime_card p)
    let φ := N.normalizerMonoidHom.comp (Subgroup.inclusion
      (show (P : Subgroup G) ≤ Subgroup.normalizer (N : Set G) from N.normalizer_eq_top ▸ le_top))
    let φ' := (MulAut.congr eN).toMonoidHom.comp (φ.comp (MulEquiv.refl P).symm.toMonoidHom)
    let f := (SemidirectProduct.mulEquivSubgroup hComp).symm.trans
      (SemidirectProduct.congr' (φ₁ := φ) eN (MulEquiv.refl P))
    obtain ⟨ψ, ⟨v⟩⟩ := semidirect_has_sylow_action (IsPGroup.of_card (p := 2) (n := 3) hP) S φ'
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
    gWith (HasNormalPrime p) (p * 8) ≤ (Set.range code).ncard := Set.ncard_le_ncard hSub (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

end Erdos1160

/-- info: 'Erdos1160.normal_prime_eight_classes_le_of_marked_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_prime_eight_classes_le_of_marked_cover
