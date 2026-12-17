module

public import Erdos1160.ElementaryExtensionChartCount
public import Erdos1160.FrattiniQuotientStructure

/-!
# Marked kernels with a rank-three quotient

A fixed action of the three quotient lifts leaves three squares and
three swaps to record in the marked Frattini subgroup.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Subgroup
open scoped BigOperators commutatorElement

namespace Erdos1160

/-- The three squares and three swaps of a fixed-action extension chart
are determined by elements of the kernel mark. -/
theorem gWith_rank_three_marked_kernel_chart_le {N Q : Type} [Group N] [Finite N] [Group Q]
    (P : FiniteGrp.{0} → Prop) (K : Subgroup N) (α : Fin 3 → MulAut N)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = 1024 → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 3 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        (∀ i, S.conjAct (x i) = α i) ∧ K.map S.inl = frattini E) :
    gWith P 1024 ≤ Nat.card K ^ 6 := by
  let A (_i : Fin 3) : Set N := K
  let B (_p : ElementarySwapPosition (Fin 3)) : Set N := K
  have hcount := gWith_elementary_extension_chart_le P 1024 α A B (Q := Q) (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hact, hK⟩ := hP E hE hPE
    have hp : IsPGroup 2 E := IsPGroup.of_card (n := 10) hE
    refine ⟨S, x, hbij, hact, ?_, ?_⟩
    · intro i
      have hs : x i ^ 2 ∈ frattini E := by
        rw [← exponentTwoLayer_top_eq_frattini hp]
        exact square_mem_exponentTwoLayer (mem_top (x i))
      obtain ⟨a, ha, he⟩ := (show x i ^ 2 ∈ K.map S.inl from hK.symm ▸ hs)
      exact ⟨⟨a, ha⟩, he.symm⟩
    · intro p
      let i := p.val.1
      let j := p.val.2
      have hc : ⁅x j, x i⁆ ∈ frattini E := by
        rw [← exponentTwoLayer_top_eq_frattini hp]
        exact mem_sup_left (commutator_mem_commutator (mem_top (x j)) (mem_top (x i)))
      have hs : x j * x i * (x i * x j)⁻¹ ∈ frattini E := by
        simpa only [commutatorElement_def, mul_inv_rev, mul_assoc] using hc
      obtain ⟨b, hb, he⟩ := (show x j * x i * (x i * x j)⁻¹ ∈ K.map S.inl from hK.symm ▸ hs)
      refine ⟨⟨b, hb⟩, ?_⟩
      change x j * x i = S.inl b * (x i * x j)
      rw [he, inv_mul_cancel_right])
  have hcard : Nat.card ↥(K : Set N) = Nat.card K := rfl
  simpa only [A, B, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard,
    show Fintype.card (ElementarySwapPosition (Fin 3)) = 3 by decide +kernel, ← pow_add,
    show 3 + 3 = 6 by decide] using hcount

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_three_marked_kernel_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_three_marked_kernel_chart_le
