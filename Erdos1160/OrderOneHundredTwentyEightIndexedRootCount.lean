module

public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.OrderOneHundredTwentyEightQuotients
import all Erdos1160.IndexedCentralTwoForwardCover

/-!
# Count order-128 groups by the finite list of quotient roots
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- Once every needed order-64 root occurs in an indexed list, the fixed-quotient
extension bounds can be added over that list. -/
theorem g_one_hundred_twenty_eight_rank_le_sum_certificate_counts {d : ℕ} (hd : d ≤ 4)
    {I : Type} [Fintype I] (parent : I → Fin 90) (root : I → ℕ) (B : I → ℕ)
    (hlist : ∀ i k, order64ChartRank i = d → k ∈ (order64OrbitChart i).nonsplitRoots →
      ∃ j, parent j = i ∧ root j = k)
    (hB : ∀ j, ∀ hf : IsCentralTwoCocycle (order64DecodedCocycle (parent j) (root j)),
      gWith (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle (parent j) (root j)) hf)) 128 ≤
        B j) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = d) 128 ≤ ∑ j, B j := by
  classical
  let C := Quotient (isIsomorphicSetoid FiniteGrp.{0})
  let X : Set C := classesWith (fun G : FiniteGrp.{0} => Group.rank G = d) 128
  let Y (j : I) : Set C := {c | ∃ hf : IsCentralTwoCocycle (order64DecodedCocycle (parent j) (root j)),
    c ∈ classesWith (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle (parent j) (root j)) hf))
      128}
  have hfinite (j : I) : (Y j).Finite := by
    apply (classes_finite 128).subset
    rintro _ ⟨_, G, ⟨hG, _⟩, rfl⟩
    exact ⟨G, hG, rfl⟩
  have hcover (c : C) (hc : c ∈ X) : ∃ j, c ∈ Y j := by
    obtain ⟨G, ⟨hG, hr⟩, rfl⟩ := hc
    obtain ⟨Z, hcenter, hZ, _, hcard, hRank⟩ :=
      order_one_hundred_twenty_eight_central_frattini_quotient hG (by omega)
    let : Z.Normal := Subgroup.normal_of_le_center hcenter
    obtain ⟨i, k, hi, hk, hf, ⟨e⟩⟩ :=
      order_sixty_four_nonsplit_root_model hcard (by omega : Group.rank (G ⧸ Z) ≤ 4)
    obtain ⟨j, hj, hroot⟩ := hlist i k (hi.trans (hRank.trans hr)) hk
    refine ⟨j, ?_⟩
    change ∃ hf' : IsCentralTwoCocycle (order64DecodedCocycle (parent j) (root j)),
      cls G ∈ classesWith
        (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle (parent j) (root j)) hf')) 128
    rw [hj, hroot]
    have he := extensionOfKernelOrder_of_quotient (E := G) Z e.symm
    rw [hZ] at he
    exact ⟨hf, G, ⟨hG, he⟩, rfl⟩
  refine (ncard_le_sum_of_cover X Y hfinite hcover).trans ?_
  apply sum_le_sum
  intro j _
  by_cases h : IsCentralTwoCocycle (order64DecodedCocycle (parent j) (root j))
  · have he : Y j = classesWith
        (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle (parent j) (root j)) h)) 128 := by
      ext c
      exact ⟨fun ⟨hc, hh⟩ => hh, fun hh => ⟨h, hh⟩⟩
    rw [he]
    exact hB j h
  · have he : Y j = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (by rintro _ ⟨h', _⟩; exact h h')
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_rank_le_sum_certificate_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twenty_eight_rank_le_sum_certificate_counts

end Erdos1160
