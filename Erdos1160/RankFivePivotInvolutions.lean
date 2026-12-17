module

public import Erdos1160.RankFiveElementaryPivot
import Mathlib.Tactic.FinCases

/-!
# Involutions centralizing a double transposition on five binary coordinates
-/

@[expose] public section

namespace Erdos1160

private abbrev N := RankFivePivotKernel
private abbrev X := ZMod 2 × ZMod 2
private instance : Fintype N := inferInstanceAs (Fintype (X × X × ZMod 2))
private instance : DecidableEq N := inferInstanceAs (DecidableEq (X × X × ZMod 2))

private def u : N := Multiplicative.ofAdd ((1,0),(0,0),0)
private def v : N := Multiplicative.ofAdd ((0,1),(0,0),0)
private def t : N := Multiplicative.ofAdd ((0,0),(0,0),1)

private abbrev Params := N × N × X × ZMod 2
private def fixed (p : X × ZMod 2) : N := Multiplicative.ofAdd (p.1,p.1,p.2)

private def read (p : Params) (x : N) : N :=
  p.1 ^ x.toAdd.1.1.val * p.2.1 ^ x.toAdd.1.2.val *
    rankFivePivot p.1 ^ x.toAdd.2.1.1.val * rankFivePivot p.2.1 ^ x.toAdd.2.1.2.val *
    fixed p.2.2 ^ x.toAdd.2.2.val

private def good (p : Params) : Prop :=
  read p p.1 = u ∧ read p p.2.1 = v ∧ read p (fixed p.2.2) = t

private instance (p : Params) : Decidable (good p) := by unfold good; infer_instance

private theorem card_good : Fintype.card {p : Params // good p} = 160 := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 1000000 in
  decide +kernel

private theorem expand : ∀ x : N, x = u ^ x.toAdd.1.1.val * v ^ x.toAdd.1.2.val *
    rankFivePivot u ^ x.toAdd.2.1.1.val * rankFivePivot v ^ x.toAdd.2.1.2.val *
    t ^ x.toAdd.2.2.val := by decide +kernel

/-- There are at most 160 involutions, including identity, in the pivot centralizer. -/
theorem card_rankFivePivotInvolutions_le :
    Nat.card {f : MulAut RankFivePivotKernel //
      (∀ x, f (rankFivePivot x) = rankFivePivot (f x)) ∧ ∀ x, f (f x) = x} ≤ 160 := by
  let I := {f : MulAut N // (∀ x, f (rankFivePivot x) = rankFivePivot (f x)) ∧ ∀ x, f (f x) = x}
  let params (f : I) : Params := (f.val u, f.val v, (f.val t).toAdd.1, (f.val t).toAdd.2.2)
  have ht (f : I) : fixed (params f).2.2 = f.val t := by
    have he := f.property.1 t
    have h : rankFivePivot t = t := by decide +kernel
    rw [h] at he
    apply Multiplicative.toAdd.injective
    exact Prod.ext rfl (Prod.ext (congrArg (fun x : N => x.toAdd.2.1) he).symm rfl)
  have hr (f : I) (x : N) : read (params f) x = f.val x := by
    conv_rhs => rw [expand x]
    simp only [map_mul, map_pow, f.property.1]
    unfold read
    rw [ht]
  let code (f : I) : {p : Params // good p} := ⟨params f, by
    unfold good
    rw [hr, hr, hr, ht]
    exact ⟨f.property.2 u, f.property.2 v, f.property.2 t⟩⟩
  have hinj : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    exact (hr f x).symm.trans ((congrArg (fun p : Params => read p x) (congrArg Subtype.val h)).trans (hr g x))
  exact (Nat.card_le_card_of_injective code hinj).trans_eq
    ((Nat.card_eq_fintype_card).trans card_good)

end Erdos1160

/-- info: 'Erdos1160.card_rankFivePivotInvolutions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_rankFivePivotInvolutions_le
