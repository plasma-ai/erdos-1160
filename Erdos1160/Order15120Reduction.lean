module

public import Erdos1160.Order15120SmallCount
public import Erdos1160.Order15120FiveAction
public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SylowMarkedTwoGenerators
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order15120

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Remaining (G : FiniteGrp.{0}) := IsSimpleGroup G ∧ ¬ SmallAction G ∧
  Nat.card (Sylow 7 G) = 120 ∧ (Nat.card (Sylow 5 G) = 126 ∨ Nat.card (Sylow 5 G) = 756)

theorem small_or_remaining (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15120) :
    SmallAction G ∨ Remaining G := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    have hd := (Nat.dvd_prime (hG ▸ hp)).mp (by decide : 2 ∣ 15120)
    omega
  let P : Sylow 5 G := default
  let Q : Sylow 7 G := default
  have h₅ (P : Sylow 5 G) := actual_incidence_conditions 5 (by decide : 2 < 15120) hG
    (by decide : 15120 = 5 * 3024) (by decide) hns P
  have h₇ (Q : Sylow 7 G) := actual_incidence_conditions 5 (by decide : 2 < 15120) hG
    (by decide : 15120 = 7 * 2160) (by decide) hns Q
  have h₅₇ := linkedSylowIncidence_of_actual (fun P => (h₅ P).1) (fun P => (h₅ P).2.1)
    Q (h₇ Q).1 (h₇ Q).2.1
  have h₇₅ := linkedSylowIncidence_of_actual (fun Q => (h₇ Q).1) (fun Q => (h₇ Q).2.1)
    P (h₅ P).1 (h₅ P).2.1
  have test : ∀ r ∈ (3024 : ℕ).divisors.filter (primeSylowIncidenceConditions 5 15120 5),
    ∀ s ∈ (2160 : ℕ).divisors.filter (primeSylowIncidenceConditions 5 15120 7),
    linkedSylowIncidence 15120 5 7 r s → linkedSylowIncidence 15120 7 5 s r →
    s = 36 ∨ r = 56 ∨ s = 540 ∨ s = 120 ∧ (r = 126 ∨ r = 756) := by decide +kernel
  have hc := test _ (Finset.mem_filter.mpr ⟨(h₅ P).2.2.1, (h₅ P).2.2.2⟩)
    _ (Finset.mem_filter.mpr ⟨(h₇ Q).2.2.1, (h₇ Q).2.2.2⟩) h₅₇ h₇₅
  by_cases hs : SmallAction G
  · exact Or.inl hs
  rcases hc with h | h | h | h
  · let H := normalizer (Q : Set G)
    have hi : H.index = 36 := Q.card_eq_index_normalizer.symm.trans h
    have hn : H ≠ ⊤ := fun he => by simp [he] at hi
    exact Or.inl (exists_embedding_of_simple_subgroup_index H hn hi)
  · exact Or.inl (small_action_of_fifty_six_fives G hG h)
  · exact Or.inl (small_action_of_five_hundred_forty_sevens G hG h)
  · exact Or.inr ⟨inferInstance, hs, h⟩

theorem simple_count_reduction : gWith (fun G => IsSimpleGroup G) 15120 ≤
    4953615037989573023204058327525120 + gWith Remaining 15120 := by
  let Q : Bool → FiniteGrp.{0} → Prop := fun b G => if b then Remaining G else IsSimpleGroup G ∧ SmallAction G
  have h := Higman.gWith_le_sum_of_order_cover (P := fun G => IsSimpleGroup G) Q (n := 15120) (by
    intro G hg hi
    let : IsSimpleGroup G := hi
    rcases small_or_remaining G hg with h | h
    · exact ⟨false, hi, h⟩
    · exact ⟨true, h⟩)
  simpa only [Fintype.sum_bool, Q, Bool.false_eq_true, ite_false, ite_true, add_comm (gWith Remaining 15120)]
    using h.trans (by simpa [Q, Fintype.sum_bool, add_comm] using Nat.add_le_add_right small_action_count (gWith Remaining 15120))

end Erdos1160.Order15120
