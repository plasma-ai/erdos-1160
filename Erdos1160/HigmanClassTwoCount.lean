module

public import Erdos1160.HigmanClassTwo
public import Erdos1160.HigmanCount

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

/-- The classes of a given binary order in this family are exactly the classes
of the spanning Higman groups of that order. -/
theorem central_elementary_square_classes_eq (n : ℕ) :
    classesWith (fun G => HasCentralElementarySquares G) (2 ^ n) =
      {x | ∃ (d k : ℕ) (b : Idx d → Fin k → ZMod 2),
        d + k = n ∧ Spans b ∧ hclass d k b = x} := by
  ext x
  constructor
  · rintro ⟨G, ⟨hG, hcenter, hsq⟩, rfl⟩
    obtain ⟨d,k,b,hb,⟨e⟩⟩ := exists_spanning_higman_of_central_squares hcenter hsq
    have hc : 2 ^ (d + k) = 2 ^ n := (card_HG b).symm.trans
      ((Nat.card_congr e.toEquiv).trans hG)
    exact ⟨d,k,b,Nat.pow_right_injective (by decide : 1 < 2) hc,hb,
      (cls_eq_iff _ _).2 ⟨e⟩⟩
  · rintro ⟨d,k,b,hn,_,rfl⟩
    refine ⟨FiniteGrp.of (HG b), ⟨?_, hasCentralElementarySquares_HG b⟩, rfl⟩
    change Nat.card (HG b) = 2 ^ n
    rw [card_HG, hn]

open Classical in
/-- Distinct coordinate dimensions give disjoint classes, so the count is a
sum of fixed-dimension class counts. -/
theorem central_elementary_square_count_eq_sum (n : ℕ) :
    gWith (fun G => HasCentralElementarySquares G) (2 ^ n) =
      ∑ d ∈ range (n + 1), ((spanning d (n - d)).image (hclass d (n - d))).card := by
  let F (d : ℕ) := (spanning d (n - d)).image (hclass d (n - d))
  have hF : classesWith (fun G => HasCentralElementarySquares G) (2 ^ n) =
      ↑((range (n + 1)).biUnion F) := by
    rw [central_elementary_square_classes_eq]
    ext x
    constructor
    · rintro ⟨d,k,b,hn,hb,hx⟩
      have hk : k = n - d := by omega
      subst k
      refine mem_coe.mpr (mem_biUnion.mpr ⟨d,mem_range.mpr (by omega),?_⟩)
      exact mem_image.mpr ⟨b,by simpa [spanning] using hb,hx⟩
    · intro hx
      obtain ⟨d,hd,hx⟩ := mem_biUnion.mp (mem_coe.mp hx)
      obtain ⟨b,hb,hx⟩ := mem_image.mp hx
      exact ⟨d,n - d,b,by rw [mem_range] at hd; omega,by simpa [spanning] using hb,hx⟩
  change (classesWith (fun G => HasCentralElementarySquares G) (2 ^ n)).ncard = _
  rw [hF, Set.ncard_coe_finset]
  apply card_biUnion
  intro d hd d' hd' hdd'
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨b,hb,he⟩ := mem_image.mp hx
  obtain ⟨c,hc,he'⟩ := mem_image.mp hx'
  obtain ⟨e⟩ : Nonempty (HG b ≃* HG c) := (cls_eq_iff _ _).mp (he.trans he'.symm)
  have hs : Spans b := by simpa [spanning] using hb
  have hs' : Spans c := by simpa [spanning] using hc
  exact hdd' (higman_dimensions_eq hs hs' e).1

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_elementary_square_classes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_elementary_square_classes_eq

/-- info: 'Erdos1160.Higman.central_elementary_square_count_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_elementary_square_count_eq_sum
