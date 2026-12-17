module

public import Erdos1160.HigmanSimsCoreLayerTransfer
public import Erdos1160.HigmanSimsOrderedPairSelection

/-!
# Relative radices of lexicographically ordered defining pairs
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

/-- Sorting an already chosen Frattini basis preserves its selected set.
Reindex the binary coordinates and compute the actual radices of the
sorted lifts, in their new order. -/
theorem exists_simsSortedLayerRadices_of_frattini_marks {A : Type*} [CommGroup A] [Finite A]
    {N d m : ℕ} (marks : Fin N → A) (hcard : Nat.card A = 2 ^ m) (piv : Fin d ↪ Fin N)
    (e : (A ⧸ frattini A) ≃* Multiplicative (Fin d → ZMod 2))
    (he : ∀ i, e (QuotientGroup.mk' (frattini A) (marks (piv i))) =
      Multiplicative.ofAdd (Pi.single i 1)) :
    ∃ (s : SimsOrderedSelection N d) (c : Composition m) (r : Fin d → ℕ),
      let v (i : Fin d) := marks (simsOrderedSelectionLabel s i)
      s.val = Finset.univ.map piv ∧ c.blocks = List.ofFn r ∧ (∀ i, 0 < r i) ∧
      closure (Set.range v) = ⊤ ∧
      (∀ i : Fin d, generatorPrefix v i.val < generatorPrefix v (i.val + 1)) ∧
      (∀ i : Fin d, (generatorPrefix v i.val).relIndex (generatorPrefix v (i.val + 1)) = 2 ^ r i) ∧
      ∃ E : ((i : Fin d) → Fin (2 ^ r i)) ≃ A,
        ∀ z, E z = relativePrefixWord v (fun i => 2 ^ r i) le_rfl z := by
  obtain ⟨s, σ, hset, hsort⟩ := exists_simsOrderedSelection_sort piv
  let v (i : Fin d) := marks (simsOrderedSelectionLabel s i)
  let b := Pi.basisFun (ZMod 2) (Fin d)
  let T := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ
  let e' := e.trans T.toAddEquiv.toMultiplicative
  have hv (i : Fin d) : e' (QuotientGroup.mk' (frattini A) (v i)) = Multiplicative.ofAdd (b i) := by
    have hi : v i = marks (piv (σ i)) := congrArg marks (hsort i)
    change e' (QuotientGroup.mk' (frattini A) (v i)) =
      Multiplicative.ofAdd (Pi.basisFun (ZMod 2) (Fin d) i)
    rw [hi, Pi.basisFun_apply]
    change Multiplicative.ofAdd
      (T (Multiplicative.toAdd (e (QuotientGroup.mk' (frattini A) (marks (piv (σ i))))))) = _
    rw [he (σ i)]
    apply congrArg (fun f : Fin d → ZMod 2 => Multiplicative.ofAdd f)
    funext j
    change (Pi.single (σ i) (1 : ZMod 2) : Fin d → ZMod 2) (σ j) =
      (Pi.single i (1 : ZMod 2) : Fin d → ZMod 2) j
    by_cases hij : i = j
    · subst j
      simp
    · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [Ne.symm hij, Ne.symm hσ]
  obtain ⟨c, r, hblocks, hpos, hgen, hstrict, hradix⟩ :=
    exists_simsRelativeIndexComposition_of_frattini_basis hcard e' b v hv
  exact ⟨s, c, r, hset, hblocks, hpos, hgen, hstrict, hradix,
    exists_simsAbelianLayerRelativeNormalForm v r hgen hradix⟩

/-- The selected subset alone determines the order of the generating lifts
in the actual abelian layer. -/
theorem exists_simsSortedLayerRadices_of_generating_tuple {A : Type*} [CommGroup A] [Finite A]
    {N m : ℕ} (marks : Fin N → A) (hgen : closure (Set.range marks) = ⊤)
    (hcard : Nat.card A = 2 ^ m) :
    let d := Group.rank A
    ∃ (s : SimsOrderedSelection N d) (c : Composition m) (r : Fin d → ℕ),
      let v (i : Fin d) := marks (simsOrderedSelectionLabel s i)
      c.blocks = List.ofFn r ∧ (∀ i, 0 < r i) ∧ closure (Set.range v) = ⊤ ∧
      (∀ i : Fin d, generatorPrefix v i.val < generatorPrefix v (i.val + 1)) ∧
      (∀ i : Fin d, (generatorPrefix v i.val).relIndex (generatorPrefix v (i.val + 1)) = 2 ^ r i) ∧
      ∃ E : ((i : Fin d) → Fin (2 ^ r i)) ≃ A,
        ∀ z, E z = relativePrefixWord v (fun i => 2 ^ r i) le_rfl z := by
  have hA : IsPGroup 2 A := IsPGroup.of_card hcard
  obtain ⟨piv, e, he⟩ := exists_simsFrattiniPivots_of_generating_tuple hA marks hgen
  obtain ⟨s, c, r, _, hr⟩ := exists_simsSortedLayerRadices_of_frattini_marks marks hcard piv e he
  exact ⟨s, c, r, hr⟩

/-- The actual ambient successor marks are the raw brackets decoded from a
subset of the predecessor and core array, in the fixed row-major order. -/
theorem exists_simsSortedCoreSuccessorPairRadices {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {a b n m : ℕ} (C : Subgroup G)
    (h₂ : (⊤ : Subgroup G).lowerCentralSeries 1 ≤ C.lowerCentralSeries 1 ⊔
      (⊤ : Subgroup G).lowerCentralSeries 2)
    (u : Fin a → (⊤ : Subgroup C).lowerCentralSeries (n + 1)) (x : Fin b → C)
    (hx : closure (Set.range x) = ⊤)
    (hu : (⊤ : Subgroup C).lowerCentralSeries (n + 1) ≤
      closure (Set.range fun i => (u i : C)) ⊔ (⊤ : Subgroup C).lowerCentralSeries (n + 2))
    (hcard : Nat.card (SimsOrdinaryLayer G (n + 2)) = 2 ^ m) :
    let d := Group.rank (SimsOrdinaryLayer G (n + 2))
    ∃ (s : SimsOrderedPairSelection a b d) (c : Composition m) (r : Fin d → ℕ),
      let v (i : Fin d) := simsSuccessorPairMark (simsCoreTermEquiv C h₂ n (u (simsOrderedPairLabel s i).1))
        (x (simsOrderedPairLabel s i).2 : G)
      c.blocks = List.ofFn r ∧ (∀ i, 0 < r i) ∧ closure (Set.range v) = ⊤ ∧
      (∀ i : Fin d, generatorPrefix v i.val < generatorPrefix v (i.val + 1)) ∧
      (∀ i : Fin d, (generatorPrefix v i.val).relIndex (generatorPrefix v (i.val + 1)) = 2 ^ r i) ∧
      ∃ E : ((i : Fin d) → Fin (2 ^ r i)) ≃ SimsOrdinaryLayer G (n + 2),
        ∀ z, E z = relativePrefixWord v (fun i => 2 ^ r i) le_rfl z := by
  let A := SimsOrdinaryLayer G (n + 2)
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G (n + 2)).is_comm.comm }
  let mark (p : Fin a × Fin b) : A :=
    simsSuccessorPairMark (simsCoreTermEquiv C h₂ n (u p.1)) (x p.2 : G)
  let flat : Fin (a * b) → A := mark ∘ finProdFinEquiv.symm
  have hflat : Set.range flat = Set.range mark := by
    change Set.range (mark ∘ finProdFinEquiv.symm) = _
    rw [Set.range_comp, finProdFinEquiv.symm.surjective.range_eq, Set.image_univ]
  have hgen : closure (Set.range flat) = ⊤ := by
    rw [hflat]
    exact simsCoreSuccessorPairMarks_generate_ambient C h₂ u x hx hu
  exact exists_simsSortedLayerRadices_of_generating_tuple flat hgen hcard

end Erdos1160.Higman
