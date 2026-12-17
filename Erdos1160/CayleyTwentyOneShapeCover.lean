module

public import Erdos1160.CayleyTwentyOneRelabel
public import Erdos1160.CayleyTwentyOneShapeData

import all Erdos1160.CayleyTwentyOneRelabel
import Mathlib.Data.List.Sublists

/-!
# Coverage of the canonical connection lists
-/

@[expose] public section

namespace Erdos1160

/-- A symmetric connection list is closed under inversion. -/
def cayley21ConnectionSymmetric (c : ℕ) (D : List (Fin 21)) : Bool :=
  D.all fun i => D.any fun j => orderTwentyOneMul c i j == 0

private def cayley21Inverse (c : ℕ) (v : Fin 21) : Fin 21 :=
  let entries : Array (Fin 21) := if c = 1 then
    #[0, 6, 5, 4, 3, 2, 1, 14, 20, 19, 18, 17, 16, 15, 7, 13, 12, 11, 10, 9, 8]
    else #[0, 6, 5, 4, 3, 2, 1, 14, 17, 20, 16, 19, 15, 18, 7, 12, 10, 8, 13, 11, 9]
  (entries[v.val]?).getD 0

set_option maxRecDepth 10000 in
private theorem cayley21Inverse_spec {c : ℕ} (hc : c = 1 ∨ c = 2) :
    Function.Involutive (cayley21Inverse c) ∧
      (∀ v : Fin 21, v ≠ 0 → cayley21Inverse c v ≠ v) ∧
      (∀ v w : Fin 21, orderTwentyOneMul c v w = 0 ↔ cayley21Inverse c v = w) := by
  unfold Function.Involutive
  rcases hc with rfl | rfl <;> decide +kernel

private def cayley21PairRepresentatives (c : ℕ) : List (Fin 21) :=
  (List.finRange 21).tail.filter fun v => decide (v < cayley21Inverse c v)

private def cayley21FromRepresentatives (c : ℕ) (T : List (Fin 21)) : List (Fin 21) :=
  (List.finRange 21).tail.filter fun v => T.contains v || T.contains (cayley21Inverse c v)

private def cayley21ConnectionCandidates (c k : ℕ) : List (List (Fin 21)) :=
  if k = 2 then (List.finRange 21).tail.sublistsLen 2
  else ((cayley21PairRepresentatives c).sublistsLen 2).map (cayley21FromRepresentatives c)

private theorem cayley21SymmetricFour_mem_candidates {c : ℕ} {D : List (Fin 21)}
    (hc : c = 1 ∨ c = 2) (hD : D.Sublist (List.finRange 21).tail) (hlen : D.length = 4)
    (hsym : cayley21ConnectionSymmetric c D = true) : D ∈ cayley21ConnectionCandidates c 4 := by
  obtain ⟨hinvol, hne, hmul⟩ := cayley21Inverse_spec hc
  let inv := cayley21Inverse c
  let p (v : Fin 21) : Bool := decide (v < inv v)
  let T := D.filter p
  let U := D.filter fun v => !p v
  have hinv (v : Fin 21) : inv (inv v) = v := hinvol v
  have hpInv (v : Fin 21) (hv : inv v < v) : p (inv v) = true := by
    apply decide_eq_true
    rwa [hinv v]
  have hclosed (v : Fin 21) (hv : v ∈ D) : inv v ∈ D := by
    obtain ⟨w, hw, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsym v hv)
    have hvw : inv v = w := (hmul v w).mp (beq_iff_eq.mp h)
    rwa [hvw]
  have hlt (v : Fin 21) (hv : v ∈ D) : v < inv v ∨ inv v < v :=
    lt_or_gt_of_ne (hne v ((mem_finRange_twenty_one_tail_iff v).mp (hD.subset hv))).symm
  have hnodup := (hD.trans (List.tail_sublist _)).nodup (List.nodup_finRange _)
  have hperm : U.Perm (T.map inv) := by
    apply (List.perm_ext_iff_of_nodup (hnodup.filter _) ((hnodup.filter _).map hinvol.injective)).mpr
    intro v
    constructor
    · intro hv
      obtain ⟨hvD, hvU⟩ := List.mem_filter.mp hv
      have hnot : ¬ v < inv v := fun h => by simp [p, h] at hvU
      exact List.mem_map.mpr ⟨inv v,
        List.mem_filter.mpr ⟨hclosed v hvD, hpInv v ((hlt v hvD).resolve_left hnot)⟩, hinv v⟩
    · intro hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hwD, hwT⟩ := List.mem_filter.mp hw
      have hwt : w < inv w := of_decide_eq_true hwT
      have hnot : ¬ inv w < w := not_lt_of_ge hwt.le
      refine List.mem_filter.mpr ⟨hclosed w hwD, ?_⟩
      change (!decide (inv w < inv (inv w))) = true
      rw [hinv w]
      simp [hnot]
  have hTlen : T.length = 2 := by
    have hp := ((List.Perm.refl T).append hperm.symm).trans (List.filter_append_perm p D)
    have hh := hp.length_eq
    simp only [List.length_append, List.length_map, hlen] at hh
    omega
  have hT : T ∈ (cayley21PairRepresentatives c).sublistsLen 2 :=
    List.mem_sublistsLen.mpr ⟨hD.filter p, hTlen⟩
  let E := cayley21FromRepresentatives c T
  have hE : E.Sublist (List.finRange 21).tail := List.filter_sublist
  have hsame (v : Fin 21) : v ∈ D ↔ v ∈ E := by
    simp only [E, cayley21FromRepresentatives, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem]
    constructor
    · intro hv
      refine ⟨hD.subset hv, ?_⟩
      rcases hlt v hv with h | h
      · exact Or.inl (List.mem_filter.mpr ⟨hv, by simp [p, h]⟩)
      · exact Or.inr (List.mem_filter.mpr ⟨hclosed v hv, hpInv v h⟩)
    · rintro ⟨_, hT | hT⟩
      · exact (List.mem_filter.mp hT).1
      · exact hinv v ▸ hclosed (inv v) (List.mem_filter.mp hT).1
  have hEnodup := (hE.trans (List.tail_sublist _)).nodup (List.nodup_finRange _)
  have hpDE := (List.perm_ext_iff_of_nodup hnodup hEnodup).mpr hsame
  have hs := List.pairwise_le_finRange 21
  have hEq : D = E :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (hs.sublist (hD.trans (List.tail_sublist _))) (hs.sublist (hE.trans (List.tail_sublist _))) hpDE
  rw [hEq]
  exact List.mem_map.mpr ⟨T, hT, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cayley21FilteredCandidates_eq_shapes {c k : ℕ}
    (hc : c = 1 ∨ c = 2) (hk : k = 2 ∨ k = 4) :
    (cayley21ConnectionCandidates c k).filter (cayley21Canonical c) = cayley21CanonicalShapes c k := by
  rcases hc with rfl | rfl <;> rcases hk with rfl | rfl <;> decide +kernel

/-- Every sorted canonical connection list with one of the two admissible
shapes occurs in the finite list for its multiplication model. -/
theorem cayley21_mem_canonical_shapes {c k : ℕ} {D : List (Fin 21)}
    (hc : c = 1 ∨ c = 2) (hk : k = 2 ∨ k = 4)
    (hD : D.Sublist (List.finRange 21).tail) (hlen : D.length = k)
    (hcan : cayley21Canonical c D = true)
    (hshape : ((k == 2) || cayley21ConnectionSymmetric c D) = true) :
    D ∈ cayley21CanonicalShapes c k := by
  rw [← cayley21FilteredCandidates_eq_shapes hc hk]
  apply List.mem_filter.mpr
  refine ⟨?_, hcan⟩
  rcases hk with rfl | rfl
  · exact List.mem_sublistsLen.mpr ⟨hD, hlen⟩
  · exact cayley21SymmetricFour_mem_candidates hc hD hlen (by simpa using hshape)

end Erdos1160

/-- info: 'Erdos1160.cayley21_mem_canonical_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cayley21_mem_canonical_shapes
