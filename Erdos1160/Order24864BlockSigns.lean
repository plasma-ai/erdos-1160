module

public import Erdos1160.Order24864MatchingCode
import Mathlib.Data.Set.Card

/-! # One orientation bit for each exchanged pair of two-point blocks -/

@[expose] public section

open Equiv

namespace Erdos1160.Order24864

abbrev Left (u : Perm (Fin 54)) := {i : Fin 54 // i < u i}

theorem card_left {u : Perm (Fin 54)} {k : ℕ} (hu : u ^ 2 = 1)
    (ht : u.cycleType = Multiset.replicate k 2) : Nat.card (Left u) = k := by
  classical
  let L : Set (Fin 54) := {i | i < u i}
  let R : Set (Fin 54) := {i | u i < i}
  have hs (i : Fin 54) : u (u i) = i := congrArg (fun e : Perm (Fin 54) => e i) hu
  let e : L ≃ R :=
    { toFun := fun i => ⟨u i, by change u (u i) < u i; rw [hs]; exact i.property⟩
      invFun := fun i => ⟨u i, by change u i < u (u i); rw [hs]; exact i.property⟩
      left_inv := fun i => Subtype.ext (hs i)
      right_inv := fun i => Subtype.ext (hs i) }
  have hdr : Disjoint L R := Set.disjoint_left.mpr (fun i hl hr =>
    (not_lt_of_gt (show i < u i from hl)) (show u i < i from hr))
  have hcover : L ∪ R = u.support := by
    ext i
    change i < u i ∨ u i < i ↔ i ∈ u.support
    rw [Perm.mem_support, ← ne_iff_lt_or_gt, ne_comm]
  have hsum := Set.ncard_union_eq hdr
  rw [hcover, Set.ncard_coe_finset, ← Perm.sum_cycleType, ht, Multiset.sum_replicate,
    nsmul_eq_mul] at hsum
  change k * 2 = L.ncard + R.ncard at hsum
  have hLR : L.ncard = R.ncard := Nat.card_congr e
  change L.ncard = k
  omega

theorem exists_matchingCode_bits {u : Perm (Fin 54)} {k : ℕ} (hu : u ^ 2 = 1)
    (ht : u.cycleType = Multiset.replicate k 2) (b : Fin 54 → Bool)
    (hp : ∀ i, b (u i) = b i) (hf : ∀ i, u i = i → b i = true) :
    ∃ bits : Fin k → Bool, ∀ i : Fin 54, b i =
      if hl : i < u i then bits ((Finite.equivFinOfCardEq (card_left hu ht)) ⟨i,hl⟩)
      else if hr : u i < u (u i) then bits ((Finite.equivFinOfCardEq (card_left hu ht)) ⟨u i,hr⟩)
      else true := by
  classical
  let e := Finite.equivFinOfCardEq (card_left hu ht)
  refine ⟨fun j => b (e.symm j).val, ?_⟩
  intro i
  have hsq : u (u i) = i := congrArg (fun v : Perm (Fin 54) => v i) hu
  by_cases hl : i < u i
  · simp only [dite_eq_left hl]
    exact (congrArg (fun a : Left u => b a.val) (e.symm_apply_apply ⟨i,hl⟩)).symm
  by_cases hr : u i < u (u i)
  · simp only [dite_eq_right hl, dite_eq_left hr]
    exact (hp i).symm.trans (congrArg (fun a : Left u => b a.val) (e.symm_apply_apply ⟨u i,hr⟩)).symm
  · simp only [dite_eq_right hl, dite_eq_right hr]
    exact hf i (by rw [hsq] at hr; omega)

end Erdos1160.Order24864
