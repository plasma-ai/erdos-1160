module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.OddTwentyOneActionCover
public import Erdos1160.PrimeTimesSmaller

/-!
# Binary extensions with quotient of order twenty-one
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

/-- A group with a binary kernel of order `2 ^ r` and quotient of order twenty-one. -/
def OddTwentyOneBinaryExtension (r : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 21 ∧ ExtensionOfKernelOrder (2 ^ r) Q E

/-- A binary kernel and an order-twenty-one complement give a split extension.
The action cover and the complement class bound control the number of classes. -/
theorem gWith_oddTwentyOneBinaryExtension_le (r : ℕ) :
    gWith (OddTwentyOneBinaryExtension r) (2 ^ r * 21) ≤
      g (2 ^ r) * 2 ^ (4 * r + 5) := by
  classical
  have hcover : gWith (OddTwentyOneBinaryExtension r) (2 ^ r * 21) ≤
      gWith (HasNormalSubgroupWith (fun _ => True) (2 ^ r)) (2 ^ r * 21) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro E ⟨hE, Q, _, N, hN, ⟨S⟩⟩
    have hnormal : S.inl.range.Normal := by
      rw [S.range_inl_eq_ker_rightHom]
      infer_instance
    exact ⟨hE, S.inl.range, hnormal, trivial,
      (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm.trans hN⟩
  have hcop : (2 ^ r).Coprime 21 := (by decide : Nat.Coprime 2 21).pow_left r
  have hHall := normal_hall_classes_le_of_action_class_bound (fun _ => True)
    (b := 2 ^ r) (c := 21) (B := 2 ^ (4 * r + 3)) (by positivity) hcop
    (fun N Q hN _ hQ => by
      let : Finite (MulAut N) :=
        Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
      let : Finite (Q →* MulAut N) :=
        Finite.of_injective (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
      obtain ⟨A, hA, hconj⟩ := exists_odd_twenty_one_action_range_predicate hN hQ
      refine gWith_fixed_semidirect_le_of_representatives N Q (2 ^ r * 21) (2 ^ (4 * r + 3))
        (fun f : {f : Q →* MulAut N // A f.range} => f.val) hA ?_
      intro φ
      obtain ⟨e, he⟩ := hconj φ
      let ψ := (MulAut.conj e).toMonoidHom.comp φ
      refine ⟨⟨ψ, he⟩, ⟨?_⟩⟩
      have heq : (MulAut.conj e).toMonoidHom.comp (φ.comp (MulEquiv.refl Q).symm.toMonoidHom) =
          ψ := by
        ext x y
        rfl
      change N ⋊[φ] Q ≃* N ⋊[ψ] Q
      rw [← heq]
      exact SemidirectProduct.congr' (φ₁ := φ) e (MulEquiv.refl Q))
  have h21 : g 21 ≤ 3 := by
    simpa only [g_prime Nat.prime_three, mul_one] using
      g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 3) (by decide)
  have hfactor : g 21 * 2 ^ (4 * r + 3) ≤ 2 ^ (4 * r + 5) := by
    calc
      _ ≤ 4 * 2 ^ (4 * r + 3) := Nat.mul_le_mul_right _ (h21.trans (by decide))
      _ = _ := by
        change (2 : ℕ) ^ 2 * 2 ^ (4 * r + 3) = _
        rw [← pow_add]
        congr 1
        omega
  have hHall' : gWith (HasNormalSubgroupWith (fun _ => True) (2 ^ r)) (2 ^ r * 21) ≤
      g (2 ^ r) * (g 21 * 2 ^ (4 * r + 3)) := by
    simpa [gWith, g] using hHall
  exact hcover.trans (hHall'.trans (Nat.mul_le_mul_left _ hfactor))

end Erdos1160

/-- info: 'Erdos1160.gWith_oddTwentyOneBinaryExtension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_oddTwentyOneBinaryExtension_le
