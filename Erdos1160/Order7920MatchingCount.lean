module

public import Erdos1160.Order2268OrbitMatching
import all Erdos1160.Order2268OrbitMatching
import Mathlib.Data.ZMod.Basic

@[expose] public section

open Equiv

namespace Erdos1160.Order7920

abbrev Points := Fin 4 ⊕ (Fin 28 × ZMod 5)

def move (r : ZMod 5) : Points → Points
  | .inl x => .inl x
  | .inr (i,b) => .inr (i,b+r)

abbrev Left (u : FreeMatching (Fin 28)) := {i : Fin 28 // i < u.val i}

theorem square {X : Type*} (t : FreeMatching X) (x : X) : t.val (t.val x) = x :=
  congrArg (fun f : Perm X => f x) t.property.1

theorem card_left (u : FreeMatching (Fin 28)) : Nat.card (Left u) = 14 := by
  classical
  let R := {i : Fin 28 // ¬ i < u.val i}
  let e : Left u ≃ R :=
    { toFun i := ⟨u.val i, by rw [square]; exact not_lt_of_gt i.property⟩
      invFun i := ⟨u.val i, by rw [square]; exact lt_of_le_of_ne (le_of_not_gt i.property) (u.property.2 i.val)⟩
      left_inv i := Subtype.ext (square _ _)
      right_inv i := Subtype.ext (square _ _) }
  let e' : Fin 28 ≃ Left u ⊕ R := (Equiv.sumCompl (fun i : Fin 28 => i < u.val i)).symm
  have h := Nat.card_congr e'
  rw [Nat.card_fin,Nat.card_sum,← Nat.card_congr e] at h
  omega

abbrev Code :=
  FreeMatching (Fin 4) × Bool × (Σ u : FreeMatching (Fin 28), Left u → ZMod 5)

noncomputable def value (c : Code) : Points → Points
  | .inl k => .inl (c.1.val k)
  | .inr (i,b) => by
      classical
      let u := c.2.2.1
      let a : ZMod 5 := if c.2.1 then 1 else -1
      by_cases h : i < u.val i
      · exact .inr (u.val i,c.2.2.2 ⟨i,h⟩ + a*b)
      · have hh : u.val i < u.val (u.val i) := by rw [square]; exact lt_of_le_of_ne (le_of_not_gt h) (u.property.2 i)
        exact .inr (u.val i,a*(b-c.2.2.2 ⟨u.val i,hh⟩))

theorem card_code : Nat.card Code ≤ 7817067139045715332031250 := by
  classical
  let F := FreeMatching (Fin 4)
  let I := FreeMatching (Fin 28)
  let _ : Fintype I := Fintype.ofFinite _
  have hF := card_freeMatching (Fin 4) (k := 2) (by rw [Nat.card_fin]) (by decide)
  have hI := card_freeMatching (Fin 28) (k := 14) (by rw [Nat.card_fin]) (by decide)
  have hs : Nat.card (Σ u : I, Left u → ZMod 5) = Nat.card I * 5^14 := by
    rw [Nat.card_sigma]
    simp_rw [Nat.card_fun,Nat.card_zmod,card_left]
    simp [← Nat.card_eq_fintype_card]
  change Nat.card (F × Bool × (Σ u : I, Left u → ZMod 5)) ≤ _
  rw [Nat.card_prod,Nat.card_prod,hs,show Nat.card Bool = 2 by simp]
  exact (Nat.mul_le_mul hF (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hI))).trans_eq (by decide)

end Erdos1160.Order7920
