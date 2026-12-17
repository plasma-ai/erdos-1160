module

public import Erdos1160.InnerAutomorphismQuotient
public import Erdos1160.TwoGeneratorSylowDefectCount

import all Erdos1160.PrimeGeneratorExtensionCount
import all Erdos1160.RankFiveNonabelianFrattiniCount

/-!
# Extension counts from outer action representatives
-/

@[expose] public section

namespace Erdos1160

/-- An outer action cover up to conjugation supplies simultaneous lift actions
for an arbitrary finite generating family. The remaining count records defects
on a binary subgroup of coprime index. -/
theorem gWith_extension_le_of_outer_action_cover_and_sylow_defects
    (N Q : Type) [Group N] [Finite N] [Group Q] [Finite Q]
    {ι : Type*} [Finite ι] (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤)
    (A : Set (Q →* (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range)))
    (hA : ∀ φ : Q →* (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range),
      ∃ u, (MulAut.conj u).toMonoidHom.comp φ ∈ A)
    {b : ℕ} (P : Subgroup Q) (hP : Nat.card P = 2 ^ b)
    (hIndex : (Nat.card N).Coprime P.index) :
    gWith (fun E => Nonempty (GroupExtension N E Q)) (Nat.card N * Nat.card Q) ≤
      Nat.card A * Nat.card N ^ (b + 1).choose 2 := by
  classical
  let π := QuotientGroup.mk' (innerRange N)
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let : Finite A := Finite.of_injective (fun f : A => (f.val : Q → (MulAut N ⧸ innerRange N)))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  choose α hα using fun (f : A) (i : ι) =>
    (QuotientGroup.mk'_surjective (innerRange N)) (f.val (q i))
  let B : Set (ι → MulAut N) := Set.range α
  have hcard : Nat.card B ≤ Nat.card A :=
    Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := α))
  have hcount := gWith_extension_le_of_sylow_defects_of_actions N Q q hq B P hP hIndex
  refine (le_trans ?_ hcount).trans (Nat.mul_le_mul_right _ hcard)
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  apply Set.image_mono
  rintro E ⟨hE, ⟨S⟩⟩
  obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
  obtain ⟨u, hu⟩ := hA φ
  let f : A := ⟨(MulAut.conj u).toMonoidHom.comp φ, hu⟩
  obtain ⟨v, hv⟩ := (QuotientGroup.mk'_surjective (innerRange N)) u
  let T := changeKernel v⁻¹ S
  choose x hx using fun i => S.rightHom_surjective (q i)
  have hmark (i : ι) : π (α f i) = π (T.conjAct (x i)) := by
    rw [show π (α f i) = f.val (q i) from hα f i]
    rw [show T.conjAct (x i) = v * S.conjAct (x i) * v⁻¹ by
      rw [show T = changeKernel v⁻¹ S from rfl, conjAct_changeKernel, inv_inv]]
    rw [map_mul, map_mul, map_inv]
    change u * φ (q i) * u⁻¹ = π v * π (S.conjAct (x i)) * (π v)⁻¹
    rw [show π v = u from hv, ← hφ, hx]
  choose y hy hact using fun i => exists_lift_with_outer_action T (x i) (α f i) (hmark i)
  exact ⟨hE, T, y, fun i => (hy i).trans (hx i), ⟨f, funext fun i => (hact i).symm⟩⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_extension_le_of_outer_action_cover_and_sylow_defects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_extension_le_of_outer_action_cover_and_sylow_defects
