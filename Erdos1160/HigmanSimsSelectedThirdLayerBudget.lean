module

public import Erdos1160.HigmanSimsSelectedThirdLayerPivots
public import Erdos1160.RankTwoGroup

/-!
# The number of fixed defining positions in the selected mixed array
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

/-- A fixed pivot subset with fixed values uses one free array position
per remaining selected cell. -/
theorem card_simsSelectedArrays_fixedPivots {N r : ℕ} {D : Type*} [Finite D]
    (sel : SimsOrderedSelection N r) (M : Set (Fin N → D)) (value : Fin N → D)
    (hfixed : ∀ x : M, ∀ i ∈ sel.val, x.val i = value i) :
    Nat.card M ≤ Nat.card D ^ (N - r) := by
  classical
  let I := {i : Fin N // i ∉ sel.val}
  let restrict (x : M) (i : I) := x.val i.val
  have hinj : Function.Injective restrict := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ sel.val
    · exact (hfixed x i hi).trans (hfixed y i hi).symm
    · exact congrFun h (⟨i, hi⟩ : I)
  have hcard : Nat.card I = N - r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      (Finset.mem_powersetCard.mp sel.property).2]
  exact (Nat.card_le_card_of_injective restrict hinj).trans_eq (by rw [Nat.card_fun, hcard])

/-- The rank of a nontrivial third factor is positive. For an elementary
abelian factor its rank equals its logarithmic order. -/
theorem simsSelectedThirdRank_budget {G : Type*} [Group G] [Finite G]
    {y : ℕ} (hy : Nat.card (SimsOrdinaryLayer G 2) = 2 ^ y) :
    (0 < y → 0 < Group.rank (SimsOrdinaryLayer G 2)) ∧
      (exponentTwoLayer (⊤ : Subgroup (SimsOrdinaryLayer G 2)) = ⊥ →
        Group.rank (SimsOrdinaryLayer G 2) = y) := by
  let T := SimsOrdinaryLayer G 2
  constructor
  · intro hy₀
    have hcard : 1 < Nat.card T := hy.symm ▸ Nat.one_lt_pow hy₀.ne' (by decide : 1 < (2 : ℕ))
    let : Nontrivial T := Finite.one_lt_card_iff_nontrivial.mp hcard
    exact Group.rank_pos T
  · intro he
    have h := index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hy)
    rw [he, Subgroup.index_bot, hy] at h
    exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) h).symm

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsSelectedArrays_fixedPivots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsSelectedArrays_fixedPivots
