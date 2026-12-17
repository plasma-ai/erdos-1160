module

public import Erdos1160.SplitActionCount
public import Erdos1160.HigmanBound
import all Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Split binary extensions with a shorter-order quotient census -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Split extensions with a binary kernel and a complement of fixed order. -/
def HasSplitBinaryOrders (r v : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2^r ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = v ∧ HasSplitPresentation N Q E

private theorem rank_le_order_bits (Q : FiniteGrp.{0}) {z : ℕ} (hq : Nat.card Q ≤ 2^z) :
    Group.rank Q ≤ z := by
  obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset Q)
  have hr : Group.rank Q ≤ (Nat.card Q).primeFactorsList.length := by
    simpa using (Group.rank_le hs).trans hcard
  apply hr.trans
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ hq
  conv_rhs => rw [← Nat.prod_primeFactorsList (Nat.card_pos (α := Q)).ne']
  have h (l : List ℕ) (hl : ∀ q ∈ l, 2 ≤ q) : 2^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.length_cons,List.prod_cons,pow_succ,mul_comm _ 2]
      exact Nat.mul_le_mul (hl q List.mem_cons_self) (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)))
  exact h _ (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le)

/-- Count split extensions using the actual order of the binary kernel. -/
theorem gWith_splitBinaryOrders_le {r v z n : ℕ} (hv : v ≤ 2^z) :
    gWith (HasSplitBinaryOrders r v) n ≤ g (2^r) * (g v * 2^(r^2*z)) := by
  apply (Higman.gWith_le_of_order_cover (Q := fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2^r ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = v ∧ True ∧ HasSplitPresentation N Q E)
    (fun _ _ ⟨N,hN,Q,hQ,h⟩ => ⟨N,hN,Q,hQ,trivial,h⟩)).trans
  apply gWith_split_le_of_kernel_and_complement_bounds _ _ _ _ (fun _ => True) (by simp)
  intro N Q hN hQ _
  let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (Q →* MulAut N) := Finite.of_injective (fun f : Q →* MulAut N => (f : Q → MulAut N)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives
  refine ⟨Q →* MulAut N,inferInstance,id,?_,fun φ => ⟨φ,⟨MulEquiv.refl _⟩⟩⟩
  apply card_monoidHom_le_card_pow_rank.trans
  have ha := card_mulAut_le_of_card_two_pow N hN
  have hd := rank_le_order_bits Q (hQ.trans_le hv)
  simpa only [pow_two,←pow_mul] using
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (pow_pos (Nat.two_pow_pos r) r) hd)

private theorem splitWindow_gap {r z : ℕ} (hr : 55 ≤ r) (hz : 4*r ≤ z) :
    (2:ℝ)/27*((r:ℝ)^3+(z:ℝ)^3)+(r:ℝ)^2*z+3*(r+z) ≤ higmanExponent (r+z) := by
  have hR : (55:ℝ) ≤ r := by exact_mod_cast hr
  have hZ : 4*(r:ℝ) ≤ z := by exact_mod_cast hz
  have h1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) z))
    (sub_nonneg.mpr hZ)
  have h2 := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (z:ℝ))
  have h3 := mul_nonneg (show (0:ℝ) ≤ z-10 by linarith only [hR,hZ]) (Nat.cast_nonneg (α := ℝ) z)
  have h4 := mul_nonneg (sub_nonneg.mpr hZ) (show (0:ℝ) ≤ 9*z+4*r by positivity)
  unfold higmanExponent
  push_cast
  nlinarith only [h1,h2,h3,h4,hR,hZ]

private theorem g_two_pow_le_split_cubic {r : ℕ} (hr : 55 ≤ r) (hpower : PowerUpperBound 56 16) :
    (g (2^r) : ℝ) ≤ 16*(2:ℝ)^((2:ℝ)/27*(r:ℝ)^3) := by
  apply (hpower r (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold higmanExponent
  push_cast
  nlinarith only [sq_nonneg (r:ℝ),Nat.cast_nonneg (α := ℝ) r]

/-- The induction bound on the complement and the effective power estimate pay for all
actions, the order sweep, and the binary kernel exponent sweep. -/
theorem scaled_gWith_splitBinaryOrders_le {m r z v n L : ℕ} (hm : r+z=m) (hr : 55 ≤ r)
    (hz : 4*r ≤ z) (hv : 0<v) (hvz : v≤2^z) (hL : 256*L≤2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*2^(2*m)*gWith (HasSplitBinaryOrders r v) n ≤ g (2^m) := by
  have hg : g v ≤ g (2^z) := by
    rcases lt_or_eq_of_le hvz with h | h
    · exact hp z (by omega) (by omega) v hv h
    · rw [h]
  have hcost := (gWith_splitBinaryOrders_le (r := r) (n := n) hvz).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg))
  have hcost' : (gWith (HasSplitBinaryOrders r v) n:ℝ) ≤
      (16*(2:ℝ)^((2:ℝ)/27*(r:ℝ)^3))*
      ((16*(2:ℝ)^((2:ℝ)/27*(z:ℝ)^3))*2^(r^2*z)) := by
    apply (show (gWith (HasSplitBinaryOrders r v) n:ℝ) ≤
      (g (2^r):ℝ)*((g (2^z):ℝ)*2^(r^2*z)) by exact_mod_cast hcost).trans
    exact mul_le_mul_of_nonneg (g_two_pow_le_split_cubic hr hpower)
      (mul_le_mul_of_nonneg_right (g_two_pow_le_split_cubic (by omega) hpower) (by positivity))
      (by positivity) (by positivity)
  have hL' : (256:ℝ)*L ≤ (2:ℝ)^m := by exact_mod_cast hL
  have hrow : (L:ℝ)*2^(2*m)*(gWith (HasSplitBinaryOrders r v) n:ℝ) ≤ g (2^m) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost' (by positivity)
      _ = (256*(L:ℝ))*2^(2*m)*(2:ℝ)^((2:ℝ)/27*(r:ℝ)^3)*
        2^((2:ℝ)/27*(z:ℝ)^3)*2^(r^2*z) := by ring
      _ ≤ (2:ℝ)^m*2^(2*m)*(2:ℝ)^((2:ℝ)/27*(r:ℝ)^3)*
        2^((2:ℝ)/27*(z:ℝ)^3)*2^(r^2*z) := by gcongr
      _ = (2:ℝ)^((2:ℝ)/27*((r:ℝ)^3+(z:ℝ)^3)+(r:ℝ)^2*z+3*m) := by
        simp only [← Real.rpow_natCast (2:ℝ),← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        congr 1
        push_cast
        ring
      _ ≤ (2:ℝ)^higmanExponent m := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        simpa [←hm] using splitWindow_gap hr hz
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hrow

end Erdos1160

/-- info: 'Erdos1160.scaled_gWith_splitBinaryOrders_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_gWith_splitBinaryOrders_le
