module

public import Erdos1160.HigmanSimsFinite8192Endpoint
public import Erdos1160.LaterPowerLightTerminal
public import Erdos1160.LaterPowerHeavyCatalogue
public import Erdos1160.LaterPowerOddTwentyOne
import all Erdos1160.LaterPowerCountedRemainder
import all Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Strict induction after both terminal catalogues -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Finset

/-- The bounded kernels, solvable groups, and the two terminal catalogues, and odd part twenty-one
share one part in 1024 of the dyadic count. -/
def LaterPowerCatalogueFamily (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  LaterPowerBoundedKernelOrSolvableFamily m n G ∨
    LaterPowerLightTerminal a m n G ∨ LaterPowerHeavyCatalogueFamily m n G ∨ oddPart n=21

theorem mul_sum_laterPowerCatalogueFamily_le {M C m L : ℕ} (a : ℕ → ℕ)
    (hm : 40430≤m) (hL : 256*(320*L)≤2^m) (hL' : 27648*L≤2^(m/2))
    (hlight : 4*L≤2^(m/4+6)) (hp : FiniteCumulative m)
    (hpower : PowerUpperBound M C) (hC : C≤16) (hM : 2*M≤m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerCatalogueFamily a m n) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let A (n : ℕ) : Fin 4 → FiniteGrp.{0} → Prop :=
    ![LaterPowerBoundedKernelOrSolvableFamily m n,
      LaterPowerLightTerminal a m n,LaterPowerHeavyCatalogueFamily m n,fun _ => oddPart n=21]
  have hrow (n : ℕ) : gWith (LaterPowerCatalogueFamily a m n) n ≤ ∑ i, gWith (A n i) n := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro _ _ (h | h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  have hbound (i : Fin 4) : (4*L)*(∑ n ∈ I, gWith (A n i) n) ≤ g (2^m) := by
    fin_cases i
    · exact mul_sum_laterPowerBoundedKernelOrSolvableFamily_le_of_40430_le hm
        (by omega) (by omega) hp hpower hC hM
    · exact mul_sum_laterPowerLightTerminal_le a (by omega) hlight
    · exact mul_sum_laterPowerHeavyCatalogueFamily_le (by omega) hpower hC hM
    · exact mul_sum_gWith_odd_twenty_one_le_of_later_power hpower (by omega) (by omega)
        ((Nat.mul_le_mul_left _ hC).trans (by omega))
  have hsum := Nat.mul_le_mul_left (4*L) (sum_le_sum (s := I) (fun n _ => hrow n))
  apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
  calc
    _ = (4*L)*(∑ n ∈ I, gWith (LaterPowerCatalogueFamily a m n) n) := (Nat.mul_assoc ..).symm
    _ ≤ (4*L)*(∑ n ∈ I, ∑ i, gWith (A n i) n) := hsum
    _ = ∑ i, (4*L)*(∑ n ∈ I, gWith (A n i) n) := by rw [sum_comm,mul_sum]
    _ ≤ ∑ _ : Fin 4, g (2^m) := sum_le_sum (fun i _ => hbound i)
    _ = _ := by simp

/-- The strict comparison reduces to the finite prefix and the weighted
nonsolvable groups outside the counted kernels and both terminal catalogues. -/
theorem sum_from_seven_of_later_power_and_catalogue_remainder
    (a : ℕ → ℕ → ℕ) {M C T : ℕ} (hpower : PowerUpperBound M C) (hC : C≤16)
    (hT : 40430≤T) (hM : 2*M≤T) (hseed : FiniteCumulative T)
    (hout : ∀ m, T≤m → FiniteCumulative m → NarrowedLargeOddPartAfterFamilyAt
      (fun n G => LaterPowerBoundedKernelFamily m n G ∨ Group.IsSolvable G ∨
        LaterPowerLightTerminal (a m) m n G ∨ LaterPowerHeavyCatalogueFamily m n G ∨ oddPart n=21) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) := by
  refine sum_from_seven_of_later_power_and_counted_remainders_of_prefix hpower hC
    (by omega) (by omega) hseed (fun m => LaterPowerCatalogueFamily (a m) m) ?_ ?_
  · intro m hm hp
    exact mul_sum_laterPowerCatalogueFamily_le (a m) (by omega)
      ((by decide : 256*(320*1024)≤2^27).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      ((by decide : 27648*1024≤2^25).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      ((by decide : 4*1024≤2^12).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      hp hpower hC (by omega)
  · intro m hm hp
    classical
    apply le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) (hout m hm hp)
    intro n hn
    have h17 := (mem_filter.mp hn).2.1
    apply Higman.gWith_le_of_order_cover
    rintro G _ ⟨hR,hF⟩
    refine ⟨hR,?_⟩
    rintro (hb | hs | hl | hh | h21)
    · exact hF (Or.inl (Or.inl hb))
    · exact hF (Or.inl (Or.inr ⟨h17,hs,hR.1,hR.2.1⟩))
    · exact hF (Or.inr (Or.inl hl))
    · exact hF (Or.inr (Or.inr (Or.inl hh)))
    · exact hF (Or.inr (Or.inr (Or.inr h21)))

/-- The power cutoff 25018 permits a finite prefix through exponent 50035. -/
theorem sum_from_seven_of_50036_prefix_and_catalogue_remainder (a : ℕ → ℕ → ℕ)
    (hseed : FiniteCumulative 50036)
    (hout : ∀ m, 50036≤m → FiniteCumulative m → NarrowedLargeOddPartAfterFamilyAt
      (fun n G => LaterPowerBoundedKernelFamily m n G ∨ Group.IsSolvable G ∨
        LaterPowerLightTerminal (a m) m n G ∨ LaterPowerHeavyCatalogueFamily m n G ∨ oddPart n=21) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_catalogue_remainder a powerUpperBound_finite_6144_endpoint
    (by decide) (by decide) (by decide) hseed hout

end Erdos1160

/-- info: 'Erdos1160.sum_from_seven_of_50036_prefix_and_catalogue_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_50036_prefix_and_catalogue_remainder
