module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ordered defining pair labels from finite subsets
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The subset of retained positions in a fixed array of length `N`. -/
abbrev SimsOrderedSelection (N d : ℕ) :=
  ↥(Finset.univ.powersetCard d : Finset (Finset (Fin N)))

/-- A selection determines its increasing enumeration of labels. -/
def simsOrderedSelectionLabel {N d : ℕ} (s : SimsOrderedSelection N d) : Fin d ↪o Fin N :=
  s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2

/-- The increasing label array and the selected subset determine each other. -/
def simsOrderedSelectionEquiv (N d : ℕ) : (Fin d ↪o Fin N) ≃ SimsOrderedSelection N d where
  toFun f := ⟨Finset.univ.map f.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  invFun := simsOrderedSelectionLabel
  left_inv f := by
    change (Finset.univ.map f.toEmbedding).orderEmbOfFin _ = f
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  right_inv s := by
    apply Subtype.ext
    exact Finset.map_orderEmbOfFin_univ _ _

/-- The exact number of possible defining-position subsets. -/
theorem card_simsOrderedSelection (N d : ℕ) : Nat.card (SimsOrderedSelection N d) = N.choose d := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- An already chosen injection can be sorted without changing its selected
positions. The permutation identifies each new position with its old one. -/
theorem exists_simsOrderedSelection_sort {N d : ℕ} (piv : Fin d ↪ Fin N) :
    ∃ (s : SimsOrderedSelection N d) (σ : Equiv.Perm (Fin d)),
      s.val = Finset.univ.map piv ∧ ∀ i, simsOrderedSelectionLabel s i = piv (σ i) := by
  let S := Finset.univ.map piv
  have hcard : S.card = d := by simp [S]
  let s : SimsOrderedSelection N d := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
  let lift (i : Fin d) : S := ⟨piv i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hbij : Function.Bijective lift := by
    refine ⟨fun _ _ h => piv.injective (congrArg Subtype.val h), ?_⟩
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp j.property
    exact ⟨i, Subtype.ext hi⟩
  let old := Equiv.ofBijective lift hbij
  let increasing := S.orderIsoOfFin hcard
  refine ⟨s, increasing.toEquiv.trans old.symm, rfl, fun i => ?_⟩
  exact (congrArg Subtype.val (old.apply_symm_apply (increasing i))).symm

/-- Pair positions use the row-major equivalence with `Fin (a*b)`. -/
abbrev SimsOrderedPairSelection (a b d : ℕ) := SimsOrderedSelection (a * b) d

/-- Recover the predecessor and core labels in the fixed order. -/
def simsOrderedPairLabel {a b d : ℕ} (s : SimsOrderedPairSelection a b d) (i : Fin d) :
    Fin a × Fin b := finProdFinEquiv.symm (simsOrderedSelectionLabel s i)

@[simp]
theorem simsOrderedPairLabel_position {a b d : ℕ} (s : SimsOrderedPairSelection a b d) (i : Fin d) :
    finProdFinEquiv (simsOrderedPairLabel s i) = simsOrderedSelectionLabel s i :=
  finProdFinEquiv.apply_symm_apply _

/-- The number of pair selections also has the complementary binomial form. -/
theorem card_simsOrderedPairSelection_choose_min {a b d : ℕ} (hd : d ≤ a * b) :
    Nat.card (SimsOrderedPairSelection a b d) = (a * b).choose (min d (a * b - d)) := by
  rw [card_simsOrderedSelection]
  by_cases h : d ≤ a * b - d
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), Nat.choose_symm hd]

end Erdos1160.Higman
