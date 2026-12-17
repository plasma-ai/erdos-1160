module

public import Erdos1160.CentralCyclicQuotientChart
public import Erdos1160.PrimeCubeElementaryCount
public import Erdos1160.PrimeCubeQuotient

/-!
# A uniform upper bound at prime-cube orders

After removing a central subgroup of prime order, the quotient is
cyclic or elementary abelian. The first case uses one residue and
the second uses three residues.
-/

@[expose] public section

namespace Erdos1160

/-- A central quotient of a group at prime-cube order needs at most one
or three residues, depending on the quotient type. -/
theorem g_prime_cube_le {p : ℕ} (hp : p.Prime) : g (p ^ 3) ≤ p + p ^ 3 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let P := HasCyclicQuotientChart (p ^ 2) p
  let Q (G : FiniteGrp.{0}) := HasPrimeCubeChart p G
  let X := classesWith P (p ^ 3)
  let Y := classesWith Q (p ^ 3)
  have hcover : (cls '' {G : FiniteGrp.{0} | Nat.card G = p ^ 3}) ⊆ X ∪ Y := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨Z, hcenter, hZ, hQ⟩ := exists_central_prime_square_quotient hp hG
    let : Z.Normal := Subgroup.normal_of_le_center hcenter
    rcases mulEquiv_prime_square_models hp hQ with he | he
    · obtain ⟨e⟩ := he
      let : IsCyclic Z := isCyclic_of_prime_card hZ
      let : IsCyclic (G ⧸ Z) := e.isCyclic.mpr inferInstance
      exact Or.inl ⟨G, ⟨hG, central_cyclic_quotient_chart_exists Z hcenter hZ hQ⟩, rfl⟩
    · obtain ⟨e⟩ := he
      let f := e.toMonoidHom.comp (QuotientGroup.mk' Z)
      have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective Z)
      have hker : f.ker = Z := by
        rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
      exact Or.inr ⟨G, ⟨hG, hasPrimeCubeChart_of_elementary_quotient hG f hf
        (hker.symm ▸ hZ) (hker.symm ▸ hcenter)⟩, rfl⟩
  have hX : X.ncard ≤ p := by
    change gWith P (p ^ 3) ≤ p
    rw [pow_succ]
    exact gWith_cyclic_quotient_chart_le _ _
  calc
    _ ≤ (X ∪ Y).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ X.ncard + Y.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hX (gWith_primeCubeChart_le hp.pos)

/-- The prime-power ceiling needed for the pointwise comparison through exponent seven. -/
theorem g_one_hundred_twenty_five_le : g 125 ≤ 130 := by
  simpa only [Nat.reducePow, Nat.reduceAdd] using g_prime_cube_le Nat.prime_five

end Erdos1160

/-- info: 'Erdos1160.g_prime_cube_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_prime_cube_le
