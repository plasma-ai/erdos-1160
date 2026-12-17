module

public import Erdos1160.Order1536DihedralRankTwoCount
public import Erdos1160.RankThreeDihedralOrbitCount
import all Erdos1160.RankThreeDihedralOrbitCount
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

private theorem not_hasExactFixed_dihedral_of_rank_le_one {N : FiniteGrp.{0}} {F : ℕ}
    (hN : Nat.card N = 256) (hr : Group.rank N ≤ 1) (hF : F < 256)
    {E : FiniteGrp.{0}} : ¬ HasExactFixedDihedralRotation N F E := by
  rintro ⟨S, d, hd⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a := S.conjAct d.rotation
  have hne : a ≠ 1 := by
    intro h
    change Nat.card {x : N // a x = x} = F at hd
    simp [h, hN] at hd
    omega
  have ha : orderOf a = 3 := orderOf_eq_prime (by
    change (S.conjAct d.rotation) ^ 3 = 1
    rw [← map_pow, d.rotation_cube, map_one]) hne
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 8) hN
  have hcard : Nat.card (MulAut (N ⧸ frattini N)) = 1 := by
    rw [card_mulAut_frattini_quotient_eq_glCard hp]
    generalize Group.rank N = r at hr ⊢
    interval_cases r <;> decide +kernel
  let : Subsingleton (MulAut (N ⧸ frattini N)) :=
    Finite.card_le_one_iff_subsingleton.mp hcard.le
  exact frattiniQuotientMulAut_ne_one_of_order_three hp a ha (Subsingleton.elim _ _)

/-- The low-rank part of each dihedral fixed-count family is controlled
by the verified rank-two bound and the order-256 rank-three kernel count. -/
theorem order1536_dihedral_small_ranks_exact_fixed_le
    (A F : ℕ) (hF : F < 256) (hA : gWith (fun N => Group.rank N = 3) 256 ≤ A) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N ≤ 3 ∧
      HasExactFixedDihedralRotation N F E) 1536 ≤ 2260729856 * F + A * (256 * F * F) := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop := ![
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 2 ∧
      HasExactFixedDihedralRotation N F E,
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 3 ∧
      HasExactFixedDihedralRotation N F E]
  have h := Higman.gWith_le_sum_of_order_cover Q (n := 1536)
    (P := fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N ≤ 3 ∧
      HasExactFixedDihedralRotation N F E) (by
    rintro _ _ ⟨N, hN, hr, h⟩
    have hlo : 2 ≤ Group.rank N := by
      by_contra! hc
      exact not_hasExactFixed_dihedral_of_rank_le_one hN (by omega) hF h
    obtain h₂ | h₃ : Group.rank N = 2 ∨ Group.rank N = 3 := by omega
    · exact ⟨0, N, hN, h₂, h⟩
    · exact ⟨1, N, hN, h₃, h⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add (order1536_dihedral_rank_two_exact_fixed_le F hF)
    (order1536_dihedral_rank_three_exact_fixed_le_of_kernel_bound A F hF hA))

end Erdos1160

/-- info: 'Erdos1160.order1536_dihedral_small_ranks_exact_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_dihedral_small_ranks_exact_fixed_le
