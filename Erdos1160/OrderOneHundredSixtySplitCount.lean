module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.OrderFortyEightNormalThree
public import Erdos1160.PrimeTimesSmaller

/-!
# Counting split groups of order one hundred sixty

For each pair of kernel and complement classes, a finite list of actions
covers the semidirect products with a nontrivial action of an element of
order five.
-/

@[expose] public section

namespace Erdos1160

private def NontrivialOrderFiveModel (N H E : FiniteGrp.{0}) : Prop :=
  ∃ φ : H →* MulAut N, (∃ r : H, orderOf r = 5 ∧ φ r ≠ 1) ∧
    Nonempty (E ≃* N ⋊[φ] H)

/-- The group splits over the given kernel, with a complement of order ten
in which an element of order five acts nontrivially. -/
def HasNontrivialOrderFiveSplit (N E : FiniteGrp.{0}) : Prop :=
  ∃ H : FiniteGrp.{0}, Nat.card H = 10 ∧
    ∃ φ : H →* MulAut N, (∃ r : H, orderOf r = 5 ∧ φ r ≠ 1) ∧
      Nonempty (E ≃* N ⋊[φ] H)

private theorem nontrivialOrderFiveModel_transport {N N' H H' E : FiniteGrp.{0}}
    (u : N ≃* N') (v : H ≃* H') (hm : NontrivialOrderFiveModel N H E) :
    NontrivialOrderFiveModel N' H' E := by
  obtain ⟨φ, ⟨r, hr, hne⟩, ⟨e⟩⟩ := hm
  let ψ := (MulAut.congr u).toMonoidHom.comp (φ.comp v.symm.toMonoidHom)
  have hψ : ψ (v r) ≠ 1 := by
    intro h
    have h' : MulAut.congr u (φ r) = 1 := by
      change MulAut.congr u (φ (v.symm (v r))) = 1 at h
      rwa [v.symm_apply_apply] at h
    exact hne ((MulAut.congr u).injective (h'.trans (map_one _).symm))
  exact ⟨ψ, ⟨v r, (v.orderOf_eq r).trans hr, hψ⟩,
    ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩

private theorem count_of_nontrivialOrderFiveModels (N H : FiniteGrp.{0}) (B : ℕ)
    (A : Finset (H →* MulAut N)) (hA : A.card ≤ B)
    (hcover : ∀ φ : H →* MulAut N, (∃ r : H, orderOf r = 5 ∧ φ r ≠ 1) →
      ∃ ψ ∈ A, Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H))) :
    gWith (NontrivialOrderFiveModel N H) 160 ≤ B := by
  let (φ : H →* MulAut N) : Finite (N ⋊[φ] H) :=
    Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm
  let F (ψ : A) := cls (FiniteGrp.of (N ⋊[ψ.val] H))
  have hsub : classesWith (NontrivialOrderFiveModel N H) 160 ⊆ Set.range F := by
    rintro _ ⟨E, ⟨_, φ, hφ, ⟨e⟩⟩, rfl⟩
    obtain ⟨ψ, hψ, ⟨v⟩⟩ := hcover φ hφ
    exact ⟨⟨ψ, hψ⟩, ((cls_eq_iff _ _).mpr ⟨e.trans v⟩).symm⟩
  calc
    gWith (NontrivialOrderFiveModel N H) 160 ≤ (Set.range F).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ Nat.card A := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = A.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ B := hA

/-- Each fixed kernel and complement contributes at most the number of
action models needed to cover that pair. -/
theorem gWith_nontrivial_order_five_split_le_of_budget (B : ℕ)
    (hcover : ∀ N H : FiniteGrp.{0}, Nat.card N = 16 → Nat.card H = 10 →
      ∃ A : Finset (H →* MulAut N), A.card ≤ B ∧
        ∀ φ : H →* MulAut N, (∃ r : H, orderOf r = 5 ∧ φ r ≠ 1) →
          ∃ ψ ∈ A, Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H))) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ HasNontrivialOrderFiveSplit N E)
      160 ≤ 28 * B := by
  calc
    _ ≤ g 16 * (2 * B) := by
      apply gWith_by_kernel_le HasNontrivialOrderFiveSplit 16 160 (2 * B)
      · rintro N N' E e ⟨H, hH, hm⟩
        exact ⟨H, hH, nontrivialOrderFiveModel_transport e.symm (MulEquiv.refl H) hm⟩
      · intro N hN
        have h := gWith_by_kernel_le (fun H E => NontrivialOrderFiveModel N H E) 10 160 B
          (fun H H' E e hm => nontrivialOrderFiveModel_transport (MulEquiv.refl N) e.symm hm)
          (fun H hH => by
            obtain ⟨A, hA, hrep⟩ := hcover N H hN hH
            exact count_of_nontrivialOrderFiveModels N H B A hA hrep)
        have hten : g 10 ≤ 2 := g_twice_prime_le_two Nat.prime_five (by decide)
        exact h.trans (Nat.mul_le_mul_right B hten)
    _ ≤ 14 * (2 * B) := Nat.mul_le_mul_right _ g_sixteen_le_fourteen
    _ = _ := by rw [← mul_assoc]; rfl

/-- Four hundred action models per fixed kernel and complement suffice for a
bound of 11,200 split groups with the given orders and nontrivial action. -/
theorem gWith_nontrivial_order_five_split_le
    (hcover : ∀ N H : FiniteGrp.{0}, Nat.card N = 16 → Nat.card H = 10 →
      ∃ A : Finset (H →* MulAut N), A.card ≤ 400 ∧
        ∀ φ : H →* MulAut N, (∃ r : H, orderOf r = 5 ∧ φ r ≠ 1) →
          ∃ ψ ∈ A, Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H))) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ HasNontrivialOrderFiveSplit N E)
      160 ≤ 11200 :=
  gWith_nontrivial_order_five_split_le_of_budget 400 hcover

end Erdos1160

/-- info: 'Erdos1160.gWith_nontrivial_order_five_split_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_order_five_split_le
