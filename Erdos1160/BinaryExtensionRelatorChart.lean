module

public import Erdos1160.PrimeTriangularExtension
public import Erdos1160.RankTwoGroup
public import Erdos1160.Classes

/-!
# Relator data for extensions with elementary binary quotient
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The standard generators of an elementary binary quotient. -/
def binaryExtensionGenerator {d : ℕ} (i : Fin d) : Multiplicative (Fin d → ZMod 2) :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem binaryExtensionGenerator_generates (d : ℕ) :
    closure (Set.range (binaryExtensionGenerator (d := d))) = ⊤ := by
  classical
  apply top_unique
  intro z _
  have hz : z = ∏ i : Fin d, Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd z i)) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  refine Subgroup.prod_mem _ fun i _ => ?_
  have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact (h (Multiplicative.toAdd z i)).elim
    (fun h0 => by simp [h0, Pi.single_zero])
    (fun h1 => by
      rw [h1]
      exact subset_closure (Set.mem_range_self i))

/-- The conjugation actions, squares, and strict commutators of binary quotient lifts. -/
structure BinaryExtensionRelatorData (N : Type*) [Group N] (d : ℕ) where
  action : Fin d → MulAut N
  square : Fin d → N
  commutator : (i : Fin d) → Fin i.val → N

/-- An actual extension realizing given relator data on the standard quotient lifts. -/
structure BinaryExtensionRelatorChart {N : Type*} [Group N] {d : ℕ}
    (c : BinaryExtensionRelatorData N d) (G : FiniteGrp.{0}) where
  extension : GroupExtension N G (Multiplicative (Fin d → ZMod 2))
  lift : Fin d → G
  lift_right (i : Fin d) : extension.rightHom (lift i) = binaryExtensionGenerator i
  action_eq (i : Fin d) : extension.conjAct (lift i) = c.action i
  square_eq (i : Fin d) : lift i ^ 2 = extension.inl (c.square i)
  commutator_eq (i : Fin d) (j : Fin i.val) :
    ⁅lift i, lift (Fin.castLE i.isLt.le j)⁆ = extension.inl (c.commutator i j)

/-- Equal kernel action and relator data determine the actual extension group. -/
theorem BinaryExtensionRelatorChart.mulEquiv {N : Type*} [Group N] {d : ℕ}
    {c : BinaryExtensionRelatorData N d} {G H : FiniteGrp.{0}}
    (p : BinaryExtensionRelatorChart c G) (q : BinaryExtensionRelatorChart c H) :
    Nonempty (G ≃* H) := by
  have hQ : Nat.card (Multiplicative (Fin d → ZMod 2)) = 2 ^ d := by
    change Nat.card (Fin d → ZMod 2) = 2 ^ d
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  let v (i : Fin d) : G × H := (p.lift i, q.lift i)
  let f := p.extension.inl.prod q.extension.inl
  have hp (i : Fin d) : v i ^ 2 ∈ f.range ⊔ PrimePresentation.generatorPrefix v i.val :=
    (show f.range ≤ f.range ⊔ PrimePresentation.generatorPrefix v i.val from le_sup_left)
      ⟨c.square i, Prod.ext (p.square_eq i).symm (q.square_eq i).symm⟩
  have hc (i j : Fin d) (hij : j < i) :
      ⁅v i, v j⁆ ∈ f.range ⊔ PrimePresentation.generatorPrefix v i.val := by
    let j' : Fin i.val := ⟨j.val, hij⟩
    exact (show f.range ≤ f.range ⊔ PrimePresentation.generatorPrefix v i.val from le_sup_left)
      ⟨c.commutator i j', Prod.ext (p.commutator_eq i j').symm (q.commutator_eq i j').symm⟩
  obtain ⟨e⟩ := PrimePresentation.extension_equiv_of_triangular_pair Nat.zero_lt_two hQ
    p.extension q.extension binaryExtensionGenerator (binaryExtensionGenerator_generates d)
    p.lift q.lift p.lift_right q.lift_right (fun i => (p.action_eq i).trans (q.action_eq i).symm) hp hc
  exact ⟨e.toMulEquiv⟩

/-- A class count is bounded by the number of available binary extension codes. -/
theorem gWith_binaryExtensionRelatorChart_le {N A : Type*} [Group N] [Finite A] {d n : ℕ}
    (data : A → BinaryExtensionRelatorData N d) :
    gWith (fun G => ∃ a, Nonempty (BinaryExtensionRelatorChart (data a) G)) n ≤ Nat.card A := by
  classical
  let P (G : FiniteGrp.{0}) := ∃ a, Nonempty (BinaryExtensionRelatorChart (data a) G)
  let X := classesWith P n
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, P G ∧ cls G = x.val := by
    obtain ⟨G, ⟨_, hG⟩, he⟩ := x.property
    exact ⟨G, hG, he⟩
  choose G hG he using hrep
  choose code hchart using hG
  have hinj : Function.Injective code := by
    intro x y hxy
    obtain ⟨p⟩ := hchart x
    obtain ⟨q⟩ := hchart y
    have q' : BinaryExtensionRelatorChart (data (code x)) (G y) := hxy.symm ▸ q
    apply Subtype.ext
    exact (he x).symm.trans (((cls_eq_iff _ _).2 (p.mulEquiv q')).trans (he y))
  exact Nat.card_le_card_of_injective code hinj

end Erdos1160

/-- info: 'Erdos1160.gWith_binaryExtensionRelatorChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_binaryExtensionRelatorChart_le
