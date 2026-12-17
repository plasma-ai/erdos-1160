module

public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.Order512RankFiveCyclicFrattini
public import Erdos1160.OrderSixteenAbelianModels
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# The rank-five abelian noncentral Frattini model cover

The Frattini subgroup has order sixteen, so its abelian models give five
counting cases. The cyclic case has a direct normalized chart bound.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- Rank five with an abelian noncentral Frattini subgroup. -/
def RankFiveAbelianNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ IsMulCommutative (frattini P) ∧ ¬ frattini P ≤ center P

/-- Rank five with a noncentral Frattini subgroup of the indicated type. -/
def RankFiveNoncentralFrattiniModel (N : Type) [Group N] (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* N) ∧ ¬ frattini P ≤ center P

/-- Sum the rank-five bounds for the five abelian Frattini types. -/
theorem order512_rank_five_abelian_noncentral_frattini_le_of_model_counts
    {a b c d : ℕ}
    (ha : gWith (RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 8 × ZMod 2))) 512 ≤ a)
    (hb : gWith (RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 4 × ZMod 4))) 512 ≤ b)
    (hc : gWith (RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2)))) 512 ≤ c)
    (hd : gWith (RankFiveNoncentralFrattiniModel (Multiplicative (Fin 4 → ZMod 2))) 512 ≤ d) :
    gWith RankFiveAbelianNoncentralFrattini 512 ≤ 2 ^ 27 + a + b + c + d := by
  let F : Fin 5 → FiniteGrp.{0} → Prop := ![
    RankFiveCyclicNoncentralFrattini,
    RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 8 × ZMod 2)),
    RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 4 × ZMod 4)),
    RankFiveNoncentralFrattiniModel (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2))),
    RankFiveNoncentralFrattiniModel (Multiplicative (Fin 4 → ZMod 2))]
  let B : Fin 5 → ℕ := ![2 ^ 27, a, b, c, d]
  have hcover (P : FiniteGrp.{0}) (hP : Nat.card P = 512) (hr : RankFiveAbelianNoncentralFrattini P) :
      ∃ i, F i P := by
    obtain ⟨hrank, hab, hn⟩ := hr
    have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
    have hN : Nat.card (frattini P) = 16 := by
      have h := (frattini P).card_mul_index
      rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hrank, hP] at h
      omega
    rcases order_sixteen_abelian_models (frattini P) hN hab.is_comm.comm with h | h | h | h | h
    · exact ⟨0, hrank, h, hn⟩
    · exact ⟨1, hrank, h, hn⟩
    · exact ⟨2, hrank, h, hn⟩
    · exact ⟨3, hrank, h, hn⟩
    · exact ⟨4, hrank, h, hn⟩
  have hB (i : Fin 5) : gWith (F i) 512 ≤ B i := by
    fin_cases i
    · exact order512_rank_five_cyclic_noncentral_frattini_le
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  calc
    _ ≤ ∑ i : Fin 5, gWith (F i) 512 := Higman.gWith_le_sum_of_order_cover F hcover
    _ ≤ ∑ i : Fin 5, B i := Finset.sum_le_sum fun i _ => hB i
    _ = _ := by simp [B, Fin.sum_univ_succ, Nat.add_assoc]

/-- The rank-five condition gives at most five complement actions per kernel. -/
theorem normal_sylow_two_order1536_rank_five_abelian_noncentral_frattini_le_five_mul :
    gWith (HasNormalSylowTwoKernel RankFiveAbelianNoncentralFrattini) 1536 ≤
      5 * gWith RankFiveAbelianNoncentralFrattini 512 := by
  apply normal_sylow_two_kernel_classes_le_of_frattini RankFiveAbelianNoncentralFrattini 9 5
  intro P _ hP
  rw [hP.1, Higman.factorization_glCard_three]
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_abelian_noncentral_frattini_le_of_model_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_abelian_noncentral_frattini_le_of_model_counts

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_five_abelian_noncentral_frattini_le_five_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_five_abelian_noncentral_frattini_le_five_mul
