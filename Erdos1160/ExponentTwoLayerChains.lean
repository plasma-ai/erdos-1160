module

public import Erdos1160.ExponentTwoLayerBranching

@[expose] public section

namespace Erdos1160

universe u

variable {G : Type u} [Group G]

/-- A child of `R` of relative index `2 ^ r`, with the commutators and squares of `R` retained. -/
abbrev ExponentTwoLayerChild (R : Subgroup G) (r : ℕ) :=
  {N : Set.Icc (exponentTwoLayer R) R // N.1.relIndex R = 2 ^ r}

/-- Descending subgroup chains of the indicated relative indices, starting at `R`. -/
def ExponentTwoLayerChains : List ℕ → Subgroup G → Type u
  | [], _ => PUnit
  | r :: rs, R => (N : ExponentTwoLayerChild R r) × ExponentTwoLayerChains rs N.1.1

/-- The sum of the binary branching exponents, starting from the dimension bound `mu`
and increasing that bound by `r * d` at a drop of codimension `r`. -/
def exponentTwoLayerChainExponent (d : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: rs, mu => r * (mu - r) + exponentTwoLayerChainExponent d rs (mu + r * d)

private theorem exponentTwoLayerChild_normal {R : Subgroup G} {r : ℕ}
    (N : ExponentTwoLayerChild R r) : N.1.1.Normal :=
  exponentTwoIntermediate_normal R N.1

private theorem exponentTwoLayerChild_finiteIndex {R : Subgroup G} [R.FiniteIndex] {r : ℕ}
    (N : ExponentTwoLayerChild R r) : N.1.1.FiniteIndex := by
  constructor
  rw [← Subgroup.relIndex_mul_index N.1.2.2, N.2]
  exact mul_ne_zero (Nat.two_pow_pos r).ne' Subgroup.FiniteIndex.index_ne_zero

private theorem finite_exponentTwoLayerChild (R : Subgroup G) [R.Normal] [Group.FG R] (r : ℕ) :
    Finite (ExponentTwoLayerChild R r) := by
  let _ := finite_exponentTwoLayerSpace R
  let _ : Finite (Submodule (ZMod 2) (ExponentTwoLayerSpace R)) :=
    Finite.of_injective (fun W => (W : Set (ExponentTwoLayerSpace R))) SetLike.coe_injective
  exact Finite.of_injective (fun N : ExponentTwoLayerChild R r => exponentTwoIntermediateSubmoduleIso R N.1)
    fun _ _ h => Subtype.ext ((exponentTwoIntermediateSubmoduleIso R).injective h)

/-- There are finitely many such chains if the initial normal subgroup has finite index
in a finitely generated ambient group. -/
theorem finite_exponentTwoLayerChains [Group.FG G] (rs : List ℕ)
    (R : Subgroup G) [R.Normal] [R.FiniteIndex] : Finite (ExponentTwoLayerChains rs R) := by
  induction rs generalizing R with
  | nil => exact inferInstanceAs (Finite PUnit)
  | cons r rs ih =>
    let _ := finite_exponentTwoLayerChild R r
    let _ : ∀ N : ExponentTwoLayerChild R r, Finite (ExponentTwoLayerChains rs N.1.1) := fun N => by
      let _ := exponentTwoLayerChild_normal N
      let _ := exponentTwoLayerChild_finiteIndex N
      exact ih N.1.1
    exact inferInstanceAs (Finite ((N : ExponentTwoLayerChild R r) × ExponentTwoLayerChains rs N.1.1))

/-- Bound the number of chains with prescribed successive codimensions. The branching
factors use the initial dimension bound `mu` and Ganea's dimension growth along each descent. -/
theorem card_exponentTwoLayerChains_le [Group.FG G] {ι : Type*} [Finite ι] (x : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (rs : List ℕ)
    (R : Subgroup G) [R.Normal] [R.FiniteIndex] (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (mu : ℕ) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) :
    Nat.card (ExponentTwoLayerChains rs R) ≤
      4 ^ rs.length * 2 ^ exponentTwoLayerChainExponent (Nat.card ι) rs mu := by
  induction rs generalizing R mu with
  | nil => simp [ExponentTwoLayerChains, exponentTwoLayerChainExponent]
  | cons r rs ih =>
    classical
    let _ := finite_exponentTwoLayerChild R r
    let _ := Fintype.ofFinite (ExponentTwoLayerChild R r)
    let _ : ∀ N : ExponentTwoLayerChild R r, Finite (ExponentTwoLayerChains rs N.1.1) := fun N => by
      let _ := exponentTwoLayerChild_normal N
      let _ := exponentTwoLayerChild_finiteIndex N
      exact finite_exponentTwoLayerChains rs N.1.1
    let B := 4 ^ rs.length * 2 ^ exponentTwoLayerChainExponent (Nat.card ι) rs (mu + r * Nat.card ι)
    have htail (N : ExponentTwoLayerChild R r) : Nat.card (ExponentTwoLayerChains rs N.1.1) ≤ B := by
      let _ := exponentTwoLayerChild_normal N
      let _ := exponentTwoLayerChild_finiteIndex N
      have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x N.1.2.2 N.1.2.1 hPhi hx N.2
      exact ih N.1.1 (N.1.2.2.trans hPhi) _ (hstep.trans (Nat.add_le_add_right hmu _))
    have hfirst : Nat.card (ExponentTwoLayerChild R r) ≤ 4 * 2 ^ (r * (mu - r)) :=
      (card_exponentTwoIntermediate_relIndex_le_four_mul_pow R r).trans <|
        Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right (by decide) <|
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmu r)
    calc
      Nat.card (ExponentTwoLayerChains (r :: rs) R) =
          ∑ N : ExponentTwoLayerChild R r, Nat.card (ExponentTwoLayerChains rs N.1.1) := Nat.card_sigma
      _ ≤ ∑ _N : ExponentTwoLayerChild R r, B := Finset.sum_le_sum fun N _ => htail N
      _ = Nat.card (ExponentTwoLayerChild R r) * B := by simp [Nat.card_eq_fintype_card]
      _ ≤ (4 * 2 ^ (r * (mu - r))) * B := Nat.mul_le_mul_right _ hfirst
      _ = _ := by
        simp only [B, List.length_cons, exponentTwoLayerChainExponent, pow_succ 4, pow_add]
        ac_rfl

end Erdos1160

/-- info: 'Erdos1160.card_exponentTwoLayerChains_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoLayerChains_le
