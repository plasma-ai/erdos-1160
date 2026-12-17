module

public import Erdos1160.MarkedOuterActionRepresentatives
public import Erdos1160.OuterActionSylowDefectCount

/-!
# Extension counts from an odd subgroup and marked generators
-/

@[expose] public section

namespace Erdos1160

/-- For a fixed binary kernel, the action count uses the odd solvable subgroup
and the additional marked generators. The remaining factor counts defects on
a binary subgroup of coprime index. -/
theorem gWith_extension_le_of_solvable_odd_subgroup_and_sylow_defects
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (H : Subgroup Q) [Group.IsSolvable H]
    {t : ℕ} (x : Fin t → Q) (hgen : H ⊔ Subgroup.closure (Set.range x) = ⊤)
    (hodd : Odd (Nat.card H))
    {b : ℕ} (P : Subgroup Q) (hP : Nat.card P = 2 ^ b)
    (hIndex : (Nat.card N).Coprime P.index) :
    let O := MulAut N ⧸ (MulAut.conj : N →* MulAut N).range
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      ((4 ^ a) ^ (Nat.card H).primeFactorsList.length * Nat.card O ^ t) *
        Nat.card N ^ (b + 1).choose 2 := by
  intro O
  let q : H ⊕ Fin t → Q := Sum.elim Subtype.val x
  have hq : Subgroup.closure (Set.range q) = ⊤ := by
    change Subgroup.closure (Set.range (Sum.elim (Subtype.val : H → Q) x)) = ⊤
    rw [Set.Sum.elim_range, Subtype.range_val, Subgroup.closure_union, Subgroup.closure_eq, hgen]
  obtain ⟨I, hI, ψ, hcard, hcover⟩ :=
    exists_outer_action_representatives_of_solvable_odd_subgroup hN H x hgen hodd
  let A : Set (Q →* O) := Set.range ψ
  have hA (φ : Q →* O) : ∃ u : O, (MulAut.conj u).toMonoidHom.comp φ ∈ A := by
    obtain ⟨i, α, hα⟩ := hcover φ
    exact ⟨_, i, hα.symm⟩
  have hcardA : Nat.card A ≤ Nat.card I :=
    Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := ψ))
  exact (gWith_extension_le_of_outer_action_cover_and_sylow_defects N Q q hq A hA P hP hIndex).trans
    (Nat.mul_le_mul_right _ (hcardA.trans hcard))

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_le_of_solvable_odd_subgroup_and_sylow_defects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_solvable_odd_subgroup_and_sylow_defects
