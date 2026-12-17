module

public import Erdos1160.FiniteModuleExchange
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Erdos1160

open CategoryTheory

variable {R : Type} [Ring R]

/-- Every split summand of a finite module is represented by one of at most its cardinality many modules. -/
theorem exists_finite_linear_summand_cover (W : ModuleCat.{0} R) [Finite W] :
    ∃ S : Finset (ModuleCat.{0} R), S.card ≤ Nat.card W ∧
      ∀ X : ModuleCat.{0} R, LinearRetract R X W → ∃ T ∈ S, Nonempty (X ≃ₗ[R] T) := by
  classical
  suffices ∀ n, ∀ (M : ModuleCat.{0} R) [Finite M], Nat.card M = n →
      ∃ S : Finset (ModuleCat.{0} R), S.card ≤ n ∧
        ∀ X : ModuleCat.{0} R, LinearRetract R X M → ∃ T ∈ S, Nonempty (X ≃ₗ[R] T) by
    exact this _ W rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M inst hM
    by_cases hn : 1 < n
    · obtain ⟨U,V,hU,hu,hv,⟨e⟩,hlocal⟩ := LinearRetract.exists_local_factor M (hM ▸ hn)
      let : Finite U := hu
      let : Finite V := hv
      have hprod := (Nat.card_congr e.toEquiv).trans hM
      rw [Nat.card_prod] at hprod
      have hsize := (Nat.mul_le_mul_right (Nat.card V) hU).trans_eq hprod
      have hlt : Nat.card V < n := by have := Nat.card_pos (α := V); omega
      obtain ⟨S,hcard,hS⟩ := ih _ hlt V rfl
      let addU (T : ModuleCat.{0} R) := ModuleCat.of R (U × T)
      refine ⟨S ∪ S.image addU, (Finset.card_union_le _ _).trans ?_, ?_⟩
      · have hi := Finset.card_image_le (f := addU) (s := S)
        omega
      · intro X hx
        obtain ⟨i,r,hr⟩ := hx
        let f := e.trans (LinearRetract.prodKerEquiv i r hr).symm
        rcases LinearRetract.exchange f hlocal with h | ⟨K,hK,⟨ex⟩⟩
        · obtain ⟨T,ht,hXT⟩ := hS X h
          exact ⟨T, Finset.mem_union_left _ ht, hXT⟩
        · obtain ⟨T,ht,⟨ek⟩⟩ := hS K hK
          exact ⟨addU T, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht),
            ⟨ex.trans ((LinearEquiv.refl R U).prodCongr ek)⟩⟩
    · let : Subsingleton M := Finite.card_le_one_iff_subsingleton.mp (hM ▸ (by omega : n ≤ 1))
      refine ⟨{M}, by have := Nat.card_pos (α := M); simp; omega, ?_⟩
      intro X hx
      obtain ⟨i,r,hr⟩ := hx
      let : Subsingleton X := ⟨fun a b => hr.injective (Subsingleton.elim (i a) (i b))⟩
      exact ⟨M, Finset.mem_singleton_self _, ⟨LinearEquiv.ofSubsingleton X M⟩⟩

/-- Direct summands recorded up to linear isomorphism. -/
def linearSummandClasses (W : ModuleCat.{0} R) : Set (Quotient (isIsomorphicSetoid (ModuleCat.{0} R))) :=
  Quotient.mk (isIsomorphicSetoid (ModuleCat.{0} R)) '' {X | LinearRetract R X W}

theorem finite_linear_summand_classes (W : ModuleCat.{0} R) [Finite W] :
    (linearSummandClasses W).Finite ∧ (linearSummandClasses W).ncard ≤ Nat.card W := by
  classical
  obtain ⟨S,hs,hcover⟩ := exists_finite_linear_summand_cover W
  let c := Quotient.mk (isIsomorphicSetoid (ModuleCat.{0} R))
  have hsub : linearSummandClasses W ⊆ c '' (S : Set (ModuleCat.{0} R)) := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨T, ht, ⟨e⟩⟩ := hcover X hX
    exact ⟨T, ht, Quotient.sound ⟨e.symm.toModuleIso⟩⟩
  have hfin := S.finite_toSet.image c
  exact ⟨hfin.subset hsub, ((Set.ncard_le_ncard hsub hfin).trans (Set.ncard_image_le S.finite_toSet)).trans (by simpa using hs)⟩

/-- Pairwise nonisomorphic split summands are bounded independently of their splittings. -/
theorem card_pairwise_nonisomorphic_linear_retracts_le {I : Type*} (W : ModuleCat.{0} R) [Finite W]
    (X : I → ModuleCat.{0} R) (hs : ∀ i, LinearRetract R (X i) W)
    (hd : ∀ i j, Nonempty (X i ≃ₗ[R] X j) → i = j) :
    Nat.card I ≤ Nat.card W := by
  classical
  let c := Quotient.mk (isIsomorphicSetoid (ModuleCat.{0} R))
  let f (i : I) : linearSummandClasses W := ⟨c (X i), X i, hs i, rfl⟩
  have hi : Function.Injective f := by
    intro i j he
    have eqc : c (X i) = c (X j) := congrArg Subtype.val he
    obtain ⟨e⟩ := (Quotient.exact eqc : Nonempty (X i ≅ X j))
    exact hd i j ⟨e.toLinearEquiv⟩
  obtain ⟨hfin,hcard⟩ := finite_linear_summand_classes W
  let : Finite (linearSummandClasses W) := hfin.to_subtype
  exact (Nat.card_le_card_of_injective f hi).trans hcard

theorem card_pairwise_nonisomorphic_binary_retracts_le {I : Type*}
    (W : ModuleCat.{0} R) [Finite W] [Module (ZMod 2) W] (X : I → ModuleCat.{0} R)
    (hs : ∀ i, LinearRetract R (X i) W) (hd : ∀ i j, Nonempty (X i ≃ₗ[R] X j) → i = j) :
    Nat.card I ≤ 2 ^ Module.finrank (ZMod 2) W := by
  let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  simpa only [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W), Nat.card_zmod] using
    card_pairwise_nonisomorphic_linear_retracts_le W X hs hd

end Erdos1160
