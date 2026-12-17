module

public import Erdos1160.LaterPowerFiniteComplementJoin
public import Erdos1160.EventualSixFactorSupport
import all Erdos1160.EventualSixFactorSupport
import all Erdos1160.LaterPowerCountedRemainder
import all Erdos1160.InductiveShortTerminal
import Mathlib.Tactic.Linarith

/-! # Binary-light radical quotients in the strict cumulative induction -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Membership is tested on the quotient of the group by its solvable radical. -/
def LaterPowerLightTerminal (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  (17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m) ∧
    HasSolvableRadicalQuotientIn (HasEventualLightTerminal a m) G

/-- On all orders below the dyadic cutoff, the binary-light terminal family admits
any multiplier up to two to the power of one quarter of the height plus six. -/
theorem mul_sum_laterPowerLightTerminal_le {m L : ℕ} (a : ℕ → ℕ)
    (hm : 256 ≤ m) (hL : L ≤ 2^(m/4+6)) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerLightTerminal a m n) n) ≤ g (2^m) := by
  classical
  have h := mul_sum_light_six_factor_le a hm hL
  rw [sum_filter] at h
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) h
  intro n _
  by_cases hn : 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m
  · rw [ite_eq_left hn]
    exact Higman.gWith_le_of_order_cover fun _ _ hG => hG.2
  · have hempty (G : FiniteGrp.{0}) : ¬ LaterPowerLightTerminal a m n G := fun hG => hn hG.1
    simp [hn,gWith,hempty]

/-- The eleven radical-quotient censuses share the allowance with the bounded kernels
and the solvable part of the narrowed remainder. -/
theorem mul_sum_bounded_kernel_solvable_or_light_terminal_le {m M C L : ℕ} (a : ℕ → ℕ)
    (hm : 60054 ≤ m) (hL : 256*(160*L) ≤ 2^m) (hL' : 13824*L ≤ 2^(m/2))
    (hk : 2*L ≤ 2^(m/4+6)) (hp : FiniteCumulative m)
    (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : 2*M ≤ m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (fun G => LaterPowerBoundedKernelOrSolvableFamily m n G ∨
      LaterPowerLightTerminal a m n G) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let A := LaterPowerBoundedKernelOrSolvableFamily m
  let B := LaterPowerLightTerminal a m
  have ha := mul_sum_laterPowerBoundedKernelOrSolvableFamily_le (L := 2*L) hm
    (by omega) (by omega) hp hpower hC hM
  have hb := mul_sum_laterPowerLightTerminal_le a (by omega : 256 ≤ m) hk
  have hrow (n : ℕ) : gWith (fun G => A n G ∨ B n G) n ≤ gWith (A n) n+gWith (B n) n := by
    let P : Fin 2 → FiniteGrp.{0} → Prop := ![A n,B n]
    have h := Higman.gWith_le_sum_of_order_cover (P := fun G => A n G ∨ B n G) P (n := n)
      (by rintro _ _ (h|h); exact ⟨0,h⟩; exact ⟨1,h⟩)
    simpa [P,Fin.sum_univ_two] using h
  have hs := sum_le_sum (s := I) (fun n _ => hrow n)
  rw [sum_add_distrib] at hs
  apply (Nat.mul_le_mul_left L hs).trans
  change 2*L*(∑ n ∈ I,gWith (A n) n) ≤ _ at ha
  change 2*L*(∑ n ∈ I,gWith (B n) n) ≤ _ at hb
  rw [Nat.mul_assoc] at ha hb
  rw [Nat.mul_add]
  omega

/-- A binary-light survivor has a noncatalogue simple direct factor in the actual
radical quotient socle. The radical quotient also exceeds one third of the cutoff in bits. -/
theorem light_terminal_survivor_quotient {m n : ℕ} (a : ℕ → ℕ) (G : FiniteGrp.{0})
    (hm : 1024 ≤ m) (hp : FinitePointwise m)
    (hrow : 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m)
    (hout : ¬ LaterPowerLightTerminal a m n G) :
    HasNoncatalogueSixFactor (FiniteGrp.of (G ⧸ solvableRadical G)) ∧
      2^(m/3) < Nat.card (G ⧸ solvableRadical G) := by
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  have hterminal : ¬ HasEventualLightTerminal a m D := fun h => hout ⟨hrow,h⟩
  refine ⟨hasNoncatalogueSixFactor_of_light_complement D (quotient_solvableRadical_no_solvable_normal_subgroup G)
    hterminal,?_⟩
  by_contra! hsmall
  let k := m/3
  have hd : 0 < Nat.card D := Nat.card_pos
  have hbound : g (Nat.card D) ≤ g (2^k) := by
    rcases lt_or_eq_of_le (show Nat.card D ≤ 2^k from hsmall) with h | h
    · exact hp k (by dsimp [k]; omega) (by dsimp [k]; omega) _ hd h
    · rw [h]
  have h3 := Nat.pow_le_pow_left (Nat.mul_div_le m 3) 3
  have hk : 3*k ≤ m := Nat.mul_div_le m 3
  change (3*k)^3 ≤ m^3 at h3
  have hnum : 135*(k^3/8+3*k+6)+(240*m^2+240*m+1080) ≤ m^3 := by
    nlinarith only [h3,hk,Nat.mul_div_le (k^3) 8,Nat.mul_le_mul_right (m^2) hm,
      Nat.mul_le_mul_right m hm,hm]
  have hbits : k^3/8+3*k ≤ eventualLightSocleBits m := by
    dsimp [eventualLightSocleBits,binaryLightSocleBits]
    omega
  apply hterminal
  refine ⟨2,?_⟩
  change gWith (fun E => solvableRadical E = ⊥) (Nat.card D) ≤ 2^(eventualLightSocleBits m)*chiefFactorEnvelope (Nat.card D)
  have hroot : gWith (fun E => solvableRadical E = ⊥) (Nat.card D) ≤ g (Nat.card D) :=
    Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite _)
  exact (((hroot.trans hbound).trans (g_two_pow_le_rank_cubic k)).trans
    (Nat.pow_le_pow_right Nat.two_pos hbits)).trans (Nat.le_mul_of_pos_right _ (chiefFactorEnvelope_pos hd))

/-- The finite prefix and the remaining nonsolvable groups suffice, after excluding
the eleven terminal families on the binary-light rows. -/
theorem sum_from_seven_of_nonsolvable_light_terminal_remainder (a : ℕ → ℕ → ℕ)
    {M C T : ℕ} (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hT : 60054 ≤ T) (hM : 2*M ≤ T)
    (hseed : FiniteCumulative T) (hout : ∀ m, T ≤ m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (fun n G => (LaterPowerBoundedKernelFamily m n G ∨ Group.IsSolvable G) ∨
        LaterPowerLightTerminal (a m) m n G) m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2^m),g n < g (2^m) := by
  refine sum_from_seven_of_later_power_and_counted_remainders_of_prefix hpower hC
    (by omega) (by omega) hseed (fun m n G => LaterPowerBoundedKernelOrSolvableFamily m n G ∨
      LaterPowerLightTerminal (a m) m n G) ?_ ?_
  · intro m hm hp
    exact mul_sum_bounded_kernel_solvable_or_light_terminal_le (a m) (by omega)
      ((by decide : 256*(160*1024) ≤ 2^26).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      ((by decide : 13824*1024 ≤ 2^24).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      ((by decide : 2*1024 ≤ 2^11).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      hp hpower hC (by omega)
  · intro m hm hp
    classical
    apply le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) (hout m hm hp)
    intro n hn
    have h17 := (mem_filter.mp hn).2.1
    apply Higman.gWith_le_of_order_cover
    rintro G _ ⟨hR,hF⟩
    refine ⟨hR,?_⟩
    rintro ((h|h)|h)
    · exact hF (Or.inl (Or.inl h))
    · exact hF (Or.inl (Or.inr ⟨h17,h,hR.1,hR.2.1⟩))
    · exact hF (Or.inr h)

/-- At the established power endpoint the strict comparison starts from the same finite prefix. -/
theorem sum_from_seven_of_60858_prefix_and_nonsolvable_light_terminal_remainder (a : ℕ → ℕ → ℕ)
    (hseed : FiniteCumulative 60858) (hout : ∀ m, 60858 ≤ m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (fun n G => (LaterPowerBoundedKernelFamily m n G ∨ Group.IsSolvable G) ∨
        LaterPowerLightTerminal (a m) m n G) m) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2^m),g n < g (2^m) :=
  sum_from_seven_of_nonsolvable_light_terminal_remainder a powerUpperBound_finite_8192_endpoint
    (by decide) (by decide) (by decide) hseed hout

end Erdos1160

/-- info: 'Erdos1160.sum_from_seven_of_60858_prefix_and_nonsolvable_light_terminal_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_60858_prefix_and_nonsolvable_light_terminal_remainder

/-- info: 'Erdos1160.light_terminal_survivor_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.light_terminal_survivor_quotient
