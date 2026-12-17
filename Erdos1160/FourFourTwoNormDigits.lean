module

public import Erdos1160.FourFourTwoElementaryActions

/-!
# Reduced square representatives and swap norm digits in the order-32 kernel
-/

@[expose] public section

open Finset GroupExtension Subgroup

namespace Erdos1160

local notation "K" => FourFourTwoKernel
local notation "W" => FourFourTwoActionParameters
local instance : Fintype K := inferInstanceAs (Fintype (ZMod 4 × ZMod 4 × ZMod 2))
local instance : DecidableEq K := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4 × ZMod 2))
local instance : Fintype W := inferInstanceAs (Fintype (Fin 6 → ZMod 2))
local instance : DecidableEq W := inferInstanceAs (DecidableEq (Fin 6 → ZMod 2))

/-- A five-bit label orders the possible square values. -/
def fourFourTwoDigit (z : K) : ℕ := z.toAdd.1.val + 4*z.toAdd.2.1.val + 16*z.toAdd.2.2.val

/-- Choose the least translate by a lift norm among fixed squares. -/
def fourFourTwoSquareAllowed (m : Bool) (s : W) (z : K) : Prop :=
  fourFourTwoMap m s z = z ∧ ∀ t : K,
    fourFourTwoDigit z ≤ fourFourTwoDigit (t * fourFourTwoMap m s t * z)

instance (m : Bool) (s : W) (z : K) : Decidable (fourFourTwoSquareAllowed m s z) := by
  unfold fourFourTwoSquareAllowed; infer_instance

private theorem normalized_square (m : Bool) (s : W) (a : K) (ha : fourFourTwoMap m s a = a) :
    ∃ z : center K, fourFourTwoSquareAllowed m s (z.val * fourFourTwoMap m s z.val * a) := by
  classical
  let α := fourFourTwoAction m s
  let n := rankFiveAbelianNorm α
  let candidates := univ.image fun t : K => fourFourTwoDigit (n t * a)
  have hh : candidates.Nonempty := (univ_nonempty (α := K)).image _
  obtain ⟨t,_,ht⟩ := mem_image.mp (candidates.min'_mem hh)
  have ht' : t ∈ center K := by rw [Subgroup.center_eq_top]; exact Subgroup.mem_top _
  refine ⟨⟨t,ht'⟩,?_,fun w => ?_⟩
  · change α (t * α t * a) = t * α t * a
    have hα : α (α t) = t := α.left_inv _
    change α a = a at ha
    rw [map_mul,map_mul,hα,ha,mul_comm (α t) t]
  · change fourFourTwoDigit (n t * a) ≤ fourFourTwoDigit (n w * (n t * a))
    rw [ht, ← mul_assoc,← map_mul]
    exact candidates.min'_le _ (mem_image.mpr ⟨w*t,mem_univ _,rfl⟩)

/-- The square and pair factors of a reduced five-row action. -/
def fourFourTwoSquareCount (m : Bool) (s : W) : ℕ := Fintype.card {z : K // fourFourTwoSquareAllowed m s z}

def fourFourTwoSwapCount (m : Bool) (s t : W) : ℕ :=
  Fintype.card {z : K // z * fourFourTwoMap m s z = 1 ∧ z * fourFourTwoMap m t z = 1}

def fourFourTwoWordBudget (m : Bool) (w : Fin 5 → W) : ℕ :=
  (∏ i, fourFourTwoSquareCount m (w i)) * ∏ p : ElementarySwapPosition (Fin 5),
    fourFourTwoSwapCount m (w p.val.1) (w p.val.2)

theorem gWith_fourFourTwoWord_le (m : Bool) (w : Fin 5 → W) (n : ℕ) :
    gWith (RankFiveAbelianActionChart (fun i => fourFourTwoAction m (w i))) n ≤ fourFourTwoWordBudget m w := by
  have h := gWith_rankFiveAbelianActionChart_norm_pair_le (fun i => fourFourTwoAction m (w i))
    (fun i => {z | fourFourTwoSquareAllowed m (w i) z}) (fun i a _ h => normalized_square m (w i) a h) n
  have hs (i : Fin 5) : Nat.card {z : K // fourFourTwoSquareAllowed m (w i) z} =
      fourFourTwoSquareCount m (w i) := Nat.card_eq_fintype_card
  have hp (p : ElementarySwapPosition (Fin 5)) : Nat.card {z : K //
      z * fourFourTwoMap m (w p.val.1) z = 1 ∧ z * fourFourTwoMap m (w p.val.2) z = 1} =
      fourFourTwoSwapCount m (w p.val.1) (w p.val.2) := Nat.card_eq_fintype_card
  change _ ≤ (∏ i, Nat.card {z : K // fourFourTwoSquareAllowed m (w i) z}) *
    ∏ p : ElementarySwapPosition (Fin 5), Nat.card {z : K //
      z * fourFourTwoMap m (w p.val.1) z = 1 ∧ z * fourFourTwoMap m (w p.val.2) z = 1} at h
  simpa only [fourFourTwoWordBudget,hs,hp] using h

end Erdos1160

/-- info: 'Erdos1160.gWith_fourFourTwoWord_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_fourFourTwoWord_le
