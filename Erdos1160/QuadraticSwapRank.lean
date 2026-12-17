module

public import Erdos1160.HigmanQuadraticRank
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Relabel the coordinates of a binary vector. -/
def binaryPermAut {d : ℕ} (s : Equiv.Perm (Fin d)) : AddAut (Fin d → ZMod 2) :=
  (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) s).toAddEquiv

/-- Relabel the two entries of an upper-triangular index and sort them again. -/
def quadraticPermIndex {d : ℕ} (s : Equiv.Perm (Fin d)) (p : Idx d) : Idx d :=
  ⟨(min (s p.val.1) (s p.val.2), max (s p.val.1) (s p.val.2)), min_le_max⟩

theorem quadraticCoordinateEquiv_binaryPermAut {d : ℕ} (s : Equiv.Perm (Fin d)) :
    (quadraticCoordinateEquiv (binaryPermAut s)).toLinearMap =
      LinearMap.funLeft (ZMod 2) (ZMod 2) (quadraticPermIndex s) := by
  apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
  intro v
  change quadraticCoordinateEquiv (binaryPermAut s) (quadraticCoordinates v) = _
  rw [quadraticCoordinateEquiv_apply]
  funext p
  change v (s p.val.1) * v (s p.val.2) =
    v (min (s p.val.1) (s p.val.2)) * v (max (s p.val.1) (s p.val.2))
  rcases le_total (s p.val.1) (s p.val.2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

private def idxKey {d : ℕ} (p : Idx d) : ℕ := d * p.val.1.val + p.val.2.val

private theorem idxKey_injective {d : ℕ} : Function.Injective (idxKey (d := d)) := by
  intro i j h
  have hd : 0 < d := Nat.zero_lt_of_lt i.val.2.isLt
  have hf : i.val.1 = j.val.1 := by
    apply Fin.ext
    have hh := congrArg (fun x => x / d) h
    simpa only [idxKey, Nat.mul_add_div hd, Nat.div_eq_of_lt i.val.2.isLt,
      Nat.div_eq_of_lt j.val.2.isLt, Nat.add_zero] using hh
  have hs : i.val.2 = j.val.2 := by
    apply Fin.ext
    have hh := congrArg (fun x => x % d) h
    simpa only [idxKey, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.val.2.isLt,
      Nat.mod_eq_of_lt j.val.2.isLt] using hh
  exact Subtype.ext (Prod.ext hf hs)

private abbrev LowerIndex {d : ℕ} (s : Idx d → Idx d) :=
  {p : Idx d // idxKey p < idxKey (s p)}

private def diffMap {d : ℕ} (s : Idx d → Idx d) :
    (Idx d → ZMod 2) →ₗ[ZMod 2] (Idx d → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) s - LinearMap.id

private theorem sub_zmod2_swap (x y : ZMod 2) : x - y = y - x := by
  revert x y
  decide +kernel

private theorem zero_sub_zmod2 (x : ZMod 2) : 0 - x = x := by
  revert x
  decide +kernel

private def differenceRangeEquiv {d : ℕ} (s : Idx d → Idx d) (hs : Function.Involutive s) :
    (LowerIndex s → ZMod 2) ≃ (diffMap s).range := by
  let lift (z : LowerIndex s → ZMod 2) (i : Idx d) : ZMod 2 :=
    if hi : idxKey i < idxKey (s i) then z ⟨i, hi⟩ else 0
  have hswap (f : Idx d → ZMod 2) (i : Idx d) : diffMap s f (s i) = diffMap s f i := by
    change f (s (s i)) - f (s i) = f (s i) - f i
    rw [hs i, sub_zmod2_swap]
  have hlow (z : LowerIndex s → ZMod 2) (i : LowerIndex s) :
      diffMap s (lift z) i.val = z i := by
    have hn : ¬ idxKey (s i.val) < idxKey (s (s i.val)) := by
      rw [hs i.val]
      exact not_lt_of_ge i.property.le
    change lift z (s i.val) - lift z i.val = z i
    simp only [lift, dite_eq_right hn, dite_eq_left i.property, zero_sub_zmod2]
  refine
    { toFun := fun z => ⟨diffMap s (lift z), ⟨lift z, rfl⟩⟩
      invFun := fun y i => y.val i.val
      left_inv := fun z => funext fun i => hlow z i
      right_inv := ?_ }
  rintro ⟨_, ⟨f, rfl⟩⟩
  apply Subtype.ext
  funext i
  change diffMap s (lift (fun j => diffMap s f j.val)) i = diffMap s f i
  rcases lt_trichotomy (idxKey i) (idxKey (s i)) with hi | hi | hi
  · exact hlow (fun j => diffMap s f j.val) ⟨i, hi⟩
  · have hfixed := idxKey_injective hi
    change lift (fun j => diffMap s f j.val) (s i) - lift (fun j => diffMap s f j.val) i =
      f (s i) - f i
    rw [← hfixed, sub_self, sub_self]
  · have hj : idxKey (s i) < idxKey (s (s i)) := by rwa [hs i]
    rw [← hswap (lift (fun j => diffMap s f j.val)) i, ← hswap f i]
    exact hlow (fun j => diffMap s f j.val) ⟨s i, hj⟩

private theorem finrank_diffMap_range {d : ℕ} (s : Idx d → Idx d) (hs : Function.Involutive s) :
    Module.finrank (ZMod 2) (diffMap s).range = Fintype.card (LowerIndex s) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Nat.card_congr (differenceRangeEquiv s hs)
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := LowerIndex s),
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
  exact (Nat.pow_right_injective (by decide : 1 < 2) h).symm

/-- The quadratic displacement rank is the number of transposed index pairs. -/
theorem quadratic_rank_binaryPermAut_of_involutive {d : ℕ} (s : Equiv.Perm (Fin d))
    (hs : Function.Involutive (quadraticPermIndex s)) :
    Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv (binaryPermAut s)).toLinearMap - LinearMap.id).range =
    Fintype.card {p : Idx d // d * p.val.1.val + p.val.2.val <
      d * (quadraticPermIndex s p).val.1.val + (quadraticPermIndex s p).val.2.val} := by
  rw [quadraticCoordinateEquiv_binaryPermAut]
  exact finrank_diffMap_range _ hs

/-- The rank-one involution representative. -/
def binarySwapOne : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- The rank-two involution representative. -/
def binarySwapTwo : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private theorem binarySwapOne_involutive : Function.Involutive (quadraticPermIndex binarySwapOne) := by
  unfold Function.Involutive
  decide +kernel

private theorem binarySwapTwo_involutive : Function.Involutive (quadraticPermIndex binarySwapTwo) := by
  unfold Function.Involutive
  decide +kernel

/-- A single coordinate swap has quadratic displacement rank three. -/
theorem quadratic_rank_binarySwapOne :
    Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv (binaryPermAut binarySwapOne)).toLinearMap - LinearMap.id).range = 3 := by
  rw [quadraticCoordinateEquiv_binaryPermAut]
  change Module.finrank (ZMod 2) (diffMap (quadraticPermIndex binarySwapOne)).range = 3
  rw [finrank_diffMap_range _ binarySwapOne_involutive]
  decide +kernel

/-- Two disjoint coordinate swaps have quadratic displacement rank four. -/
theorem quadratic_rank_binarySwapTwo :
    Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv (binaryPermAut binarySwapTwo)).toLinearMap - LinearMap.id).range = 4 := by
  rw [quadraticCoordinateEquiv_binaryPermAut]
  change Module.finrank (ZMod 2) (diffMap (quadraticPermIndex binarySwapTwo)).range = 4
  rw [finrank_diffMap_range _ binarySwapTwo_involutive]
  decide +kernel

end Erdos1160.Higman
