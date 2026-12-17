module

public import Erdos1160.CentralChildPacketDimension
public import Erdos1160.RankFourChildKeyAggregation
public import Erdos1160.RankFourChildKeySemantics
import all Erdos1160.RankFourProjectedGrowthBudget

/-!
# The rank-four order-64 root certificate interpreted on its actual first children
-/

@[expose] public section

open Finset Subgroup
open Erdos1160.BinaryPivot Erdos1160.RankFourChildKeys

namespace Erdos1160.CentralChild

/-- Each stored triple is a true equation in the labeled root. -/
def RootTermsCertified (j : Fin 68) (D : BarPacket) : Prop :=
  let R := rankFour64Representative j
  ∀ (hf : IsCentralTwoCocycle (order64DecodedCocycle R.parentIndex R.parentRoot))
    (f : R.RootModel hf → R.RootModel hf → ZMod 2), IsCentralTwoCocycle f →
    (rankFour64MarkedWords j hf).ColumnsNormalized f →
    ∀ d : ParentData (R.RootModel hf), Admissible (c := f) (rankFour64MarkedWords j hf) d →
    ∀ t ∈ D.terms, BarTerm.Realizes (Q := R.RootModel hf) t (order64RootLabels R.parentIndex).symm f d.action
      (R.normalizedCocycleFreeAssignment (rankFour64RepresentativePivots_checked j) hf f)
      (d.action ∘ (rankFour64MarkedWords j hf).generator)

private theorem rowValue_cast {s t : ℕ} (h : s=t) (x : Fin t → ZMod 2) (r : ℕ) :
    rowValue (fun i : Fin s => x (Fin.cast h i)) r = rowValue x r := by subst s; rfl

private theorem pack_cast {s t : ℕ} (h : s=t) (x : Fin t → ZMod 2) :
    packBinaryCoefficients (fun i : Fin s => x (Fin.cast h i)) = packBinaryCoefficients x := by subst s; rfl

private theorem rank_four_tree_normalized (R : Order128RootChart) (hR : R.Checked) (hr : R.rank = 4)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle R.parentIndex R.parentRoot))
    {f : R.RootModel hf → R.RootModel hf → ZMod 2} (h : (R.rankFourCheckedWords hR hr hf).ColumnsNormalized f) :
    (R.checkedGeneratorWords hR hf).ColumnsNormalized f := by
  intro a i hi
  let e := finCongr hr
  let w := R.checkedGeneratorWords hR hf
  have h' := h a (e i)
  change ((w.word (a * w.generator (e.symm (e i)))).map e =
    (w.word a).map e ++ [e i]) → f a (w.generator (e.symm (e i))) = 0 at h'
  rw [e.symm_apply_apply] at h'
  apply h'
  rw [hi, List.map_append, List.map_cons, List.map_nil]

/-- All existing marked first children satisfy the packed dimension certificate. -/
theorem actual_child_dimension_of_bar_packets (packet : Fin 68 → BarPacket)
    (hwidth : ∀ j, (packet j).width = width j) (hpos : ∀ j, 0 < (packet j).width)
    (hrows : ∀ j, (packet j).rows = rows j)
    (hcheck : ∀ j (i : Fin (packet j).cycles.size), (packet j).Checked i.val)
    (hrefs : ∀ j (i : Fin (packet j).cycles.size) t, t ∈ (packet j).cycleTerms i.val → t ∈ (packet j).terms)
    (hterms : ∀ j, RootTermsCertified j (packet j)) : ChildDimensionCertificate := by
  intro j hf
  dsimp only
  intro N f hc hn hz hk
  let R := rankFour64Representative j
  let w := rankFour64MarkedWords j hf
  let D := packet j
  let A := R.normalizedCocycleFreeAssignment (rankFour64RepresentativePivots_checked j) hf
  have hd : D.width = R.free.length := (hwidth j).trans ((width_eq_freeCount j).trans R.free_length.symm)
  let x (i : Fin D.width) := A f (Fin.cast hd i)
  have ha : packBinaryCoefficients x = assignment j hf f := pack_cast hd (A f)
  have hparent : Nat.card (Normalized w) ≤ 2^D.width := by
    let enc (u : Normalized w) := A u.val
    have hi : Function.Injective enc := by
      intro u v hu
      let into (a : Normalized w) : Normalized (R.checkedGeneratorWords (rankFour64RepresentativePivots_checked j) hf) :=
        ⟨a.val,a.property.1,rank_four_tree_normalized R _ (rankFour64Representative_rank j) hf a.property.2⟩
      have he := R.normalized_cocycle_free_assignment_injective (rankFour64RepresentativePivots_checked j) hf
        (a₁ := into u) (a₂ := into v) hu
      exact Subtype.ext (congrArg (fun z : Normalized (R.checkedGeneratorWords (rankFour64RepresentativePivots_checked j) hf) => z.val) he)
    exact (Nat.card_le_card_of_injective _ hi).trans_eq (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hd])
  have h := packet_relation_finrank w D (hcheck j) (order64RootLabels R.parentIndex).symm rfl
    hc hn hz x (hpos j) hparent (by
      intro d he i t ht
      have ht' := hterms j hf f hc hn d he t (hrefs j i t ht)
      simpa only [BarTerm.Realizes, x, rowValue_cast] using ht')
    (card_feasible_parent_keys_le D.width D.rows (packBinaryCoefficients x))
  rw [ha,hwidth,hrows] at h
  let : N.1.1.Normal := exponentTwoIntermediate_normal _ N.1
  have hker : N.1.1 = (FreeGroup.lift (fun i => base hc (w.generator i))).ker := hk
  exact (exponentTwoLayerSpace_finrank_congr hker).trans_le h

end Erdos1160.CentralChild
