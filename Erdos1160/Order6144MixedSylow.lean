module

public import Erdos1160.DihedralBoundedFixedRotationCount
public import Erdos1160.Order3072MixedSylow
import Erdos1160.BinaryInvolutionSum
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount
import all Erdos1160.Order768NormalSylowBudget

/-!
# The mixed Sylow families at order 6144

Four Sylow three subgroups give a symmetric quotient with a kernel of order 256.
In all other mixed cases the dihedral rotation fixes at most 64 elements of
the Sylow two-core.
-/

@[expose] public section

open CategoryTheory Equiv Finset

namespace Erdos1160

/-- In the dihedral branch the kernel is the normal core of the given Sylow two subgroup.
Its rotation fixes one, four, sixteen, or sixty-four elements. -/
theorem order6144_mixed_sylow_core_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 6144)
    (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalThree G) (P : Sylow 2 G) :
    ExtensionOfKernelOrder 256 (Perm (Fin 4)) G ∨
      Nat.card P.normalCore = 1024 ∧
        ∃ S : GroupExtension P.normalCore G (DihedralGroup 3), S.inl = P.normalCore.subtype ∧
          ∃ d : S.DihedralLifts, let c := Nat.card {x : P.normalCore // S.conjAct d.rotation x = x}
            c = 1 ∨ c = 4 ∨ c = 16 ∨ c = 64 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG' : Nat.card G = 3 * 2 ^ 11 := hG
  obtain ⟨hk, S, hS, d, hprod⟩ :=
    odd_part_three_normal_core_rotation_fixed G 11 hG' P (fun h => h2 ⟨P, h⟩)
  let c := Nat.card {x : P.normalCore // S.conjAct d.rotation x = x}
  change Nat.card (Sylow 3 G) * c = 1024 at hprod
  have hn : Nat.card (Sylow 3 G) ≠ 1 := by
    intro he
    let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp he.le
    let T : Sylow 3 G := default
    have hT := (sylow_card_index_of_card_eq_two_pow_mul_prime T (by decide)
      (hG'.trans (mul_comm _ _))).1
    exact h3 ⟨T, T.normal_of_subsingleton, hT⟩
  have test : ∀ n ∈ (1024 : ℕ).divisors, n ≡ 1 [MOD 3] → n ≠ 1 →
      n = 4 ∨ n = 16 ∨ n = 64 ∨ n = 256 ∨ n = 1024 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨⟨c, hprod.symm⟩, by decide⟩)
      (card_sylow_modEq_one 3 G) hn with h4 | hrest
  · rcases odd_part_three_of_four_sylows hG' h4 with ⟨N, hN, hNc⟩ | ⟨f, hf, hker⟩
    · have hp : Nat.card N = 2 ^ (Nat.card G).factorization 2 := by
        rw [hNc, hG]
        decide +kernel
      exact (h2 ⟨Sylow.ofCard N hp, hN⟩).elim
    have hk' : Nat.card f.ker = 256 := by omega
    exact Or.inl (hk' ▸ extensionOfKernelOrder_of_quotient f.ker
      (QuotientGroup.quotientKerEquivOfSurjective f hf))
  · refine Or.inr ⟨hk, S, hS, d, ?_⟩
    change c = 1 ∨ c = 4 ∨ c = 16 ∨ c = 64
    rcases hrest with h | h | h | h <;> rw [h] at hprod <;> omega

/-- The normal-core reduction in the bounded rotation form used for extension counting. -/
theorem order6144_mixed_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 6144)
    (h2 : ¬ HasNormalSylowTwo G) (h3 : ¬ HasNormalThree G) :
    ExtensionOfKernelOrder 256 (Perm (Fin 4)) G ∨
      ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ HasAtMostFixedDihedralRotation N 64 G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  rcases order6144_mixed_sylow_core_cases G hG h2 h3 P with h | ⟨hk, S, _, d, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨FiniteGrp.of P.normalCore, hk, S, d, ?_⟩
    dsimp only at hd
    rcases hd with h | h | h | h <;> exact h.trans_le (by decide)

private def order6144SymmetricKernelWeight (r : ℕ) : ℕ :=
  binaryInvolutionSum r * 2 ^ (r * (8 - r)) *
    3 ^ (r / 2 + (r / 2).factorial.factorization 3) * 256 ^ 2

private theorem order6144_symmetric_kernel_weight (N : FiniteGrp.{0}) (hN : Nat.card N = 256) :
    gWith (fun G => Nonempty (GroupExtension N G (Perm (Fin 4)))) 6144 ≤
      order6144SymmetricKernelWeight (Group.rank N) := by
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 8) hN
  have ha := card_mulAut_frattini_involutive_le_involutionSum N hp (n := 8) hN
  have h := gWith_symmetric_four_binary_fixed_kernel_le hp (m := 256)
    (dvd_of_eq hN) (by decide) ha
  have hz : Nat.card (Subgroup.center N) ≤ 256 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  rw [hN] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2))

/-- Sum the symmetric quotient extensions against the nine kernel rank counts. -/
theorem gWith_order6144_symmetric_four_le :
    gWith (ExtensionOfKernelOrder 256 (Perm (Fin 4))) 6144 ≤ 364106528263594695458816 := by
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (Perm (Fin 4)))
  let Q (r : Fin 9) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = r.val ∧ P N E
  have hQ (r : Fin 9) : gWith (Q r) 6144 ≤
      gWith (fun N => Group.rank N = r.val) 256 * order6144SymmetricKernelWeight r.val := by
    apply gWith_by_restricted_kernel_le _ P 256 6144 (order6144SymmetricKernelWeight r.val)
    · exact fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩
    · intro N hN hr
      rw [← hr]
      exact order6144_symmetric_kernel_weight N hN
  calc
    _ ≤ ∑ r, gWith (Q r) 6144 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hS⟩
      have hr := rank_le_of_card_two_pow N (a := 8) hN
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, hS⟩
    _ ≤ ∑ r, order256RankCap r * order6144SymmetricKernelWeight r.val :=
      sum_le_sum fun r _ => (hQ r).trans (Nat.mul_le_mul_right _ (order256_rank_le_cap r))
    _ = _ := by decide +kernel

/-- Only the bounded dihedral family remains in the mixed Sylow count. -/
theorem gWith_order6144_mixed_sylow_le_dihedral :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 6144 ≤
      364106528263594695458816 +
        gWith (fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧
          HasAtMostFixedDihedralRotation N 64 G) 6144 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![ExtensionOfKernelOrder 256 (Perm (Fin 4)),
    fun G => ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ HasAtMostFixedDihedralRotation N 64 G]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 6144)
    (P := fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (by
      rintro G hG ⟨h2, h3⟩
      rcases order6144_mixed_sylow_cases G hG h2 h3 with hs | hd
      · exact ⟨0, hs⟩
      · exact ⟨1, hd⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add_right gWith_order6144_symmetric_four_le _)

end Erdos1160

/-- info: 'Erdos1160.order6144_mixed_sylow_core_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order6144_mixed_sylow_core_cases

/-- info: 'Erdos1160.gWith_order6144_symmetric_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order6144_symmetric_four_le
