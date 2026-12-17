module

public import Erdos1160.Order24864PrimeChart
public import Erdos1160.Order24864PairMoverCount

/-! # Coordinates for the four fixed points and the 54 transpositions -/

@[expose] public section

open Equiv

namespace Erdos1160.Order24864

def toBlocks : RotPoints → BlockPoints
  | .inl () => .inl 0
  | .inr (i,a) =>
    let v := a.toAdd.val
    if v = 0 then .inl (Fin.ofNat 4 (i.val+1))
    else .inr (Fin.ofNat 54 (18*i.val + (min v (37-v) - 1)), decide (18 < v))

def fromBlocks : BlockPoints → RotPoints
  | .inl z =>
    if z.val = 0 then .inl ()
    else .inr (Fin.ofNat 3 (z.val-1),1)
  | .inr (i,b) =>
    let v : ZMod 37 := (i.val % 18 + 1 : ℕ)
    .inr (Fin.ofNat 3 (i.val / 18), Multiplicative.ofAdd (if b then -v else v))

set_option maxRecDepth 4096 in
def blockEquiv : RotPoints ≃ BlockPoints where
  toFun := toBlocks
  invFun := fromBlocks
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem blockEquiv_base : blockEquiv basePoint = .inl 0 := rfl
theorem blockEquiv_other : blockEquiv otherPoint = .inl 1 := rfl

set_option maxRecDepth 4096 in
theorem blockEquiv_mirror : ∀ x : RotPoints, blockEquiv (mirror x) = flip (blockEquiv x) := by
  decide +kernel

private theorem left_pair_test :
    ∀ u : Perm (Fin 4), u ^ 2 = 1 → (∀ a, u a ≠ a) → u 0 = 1 →
      ∀ a : Fin 4, u a = ![1,0,3,2] a := by
  decide +kernel

theorem left_action_of_swap (w : Perm BlockPoints) (hs : w ^ 2 = 1)
    (hfree : ∀ x, w x ≠ x) (hc : ∀ x, w (flip x) = flip (w x))
    (hmove : w (.inl 0) = .inl 1) : ∀ a : Fin 4, w (.inl a) = .inl (![1,0,3,2] a) := by
  have hleft (a : Fin 4) : ∃ b : Fin 4, w (.inl a) = .inl b := by
    rcases he : w (.inl a) with b | ⟨i,b⟩
    · exact ⟨b,rfl⟩
    · have h := hc (.inl a)
      change w (.inl a) = flip (w (.inl a)) at h
      rw [he] at h
      have hh : b = !b := congrArg Prod.snd (Sum.inr.inj h)
      cases b <;> contradiction
  choose u hu using hleft
  have hsq (a : Fin 4) : u (u a) = a := by
    have h : w (w (.inl a)) = .inl a := congrArg (fun e : Perm BlockPoints => e (.inl a)) hs
    rw [hu, hu] at h
    exact Sum.inl.inj h
  let l : Perm (Fin 4) := ⟨u,u,hsq,hsq⟩
  have hl2 : l ^ 2 = 1 := by ext1 a; exact hsq a
  have hlf (a : Fin 4) : l a ≠ a := fun h => hfree (.inl a) ((hu a).trans (congrArg Sum.inl h))
  have hlm : l 0 = 1 := Sum.inl.inj ((hu 0).symm.trans hmove)
  exact fun a => (hu a).trans (congrArg Sum.inl (left_pair_test l hl2 hlf hlm a))

end Erdos1160.Order24864
