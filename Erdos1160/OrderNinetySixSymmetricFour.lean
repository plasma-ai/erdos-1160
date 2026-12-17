module

public import Erdos1160.CyclicFourLiftData
public import Erdos1160.OrderFourAndSix
public import Erdos1160.TwoThreeFourKleinCover
import all Erdos1160.SymmetricFourCentralExtension

/-!
# Symmetric quotients at order ninety-six

The cyclic and Klein four kernels each admit at most twenty lift models.
The triangle presentation transfers these finite counts to extensions.
-/

@[expose] public section

open Equiv CategoryTheory

namespace Erdos1160

private abbrev SymmetricFour := Perm (Fin 4)
private abbrev KleinKernel := Multiplicative (ZMod 2 × ZMod 2)

private theorem symmetric_four_two_three_generates :
    Subgroup.closure ({twoPermutation, threePermutation} : Set SymmetricFour) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨i, hi⟩ := generatorWords_cover g
  rw [← hi]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  cases b <;> exact Subgroup.subset_closure (by simp)

private theorem gWith_symmetric_four_extension_le_of_kernelEquiv {N H : Type} [Group N] [Group H]
    (e : N ≃* H) : gWith (fun G => Nonempty (GroupExtension N G SymmetricFour)) 96 ≤
      gWith (fun G => Nonempty (GroupExtension H G SymmetricFour)) 96 := by
  change (classesWith (fun G => Nonempty (GroupExtension N G SymmetricFour)) 96).ncard ≤
    (classesWith (fun G => Nonempty (GroupExtension H G SymmetricFour)) 96).ncard
  apply Set.ncard_le_ncard _ (classesWith_finite _ _)
  rintro _ ⟨G, ⟨hG, ⟨S⟩⟩, rfl⟩
  exact ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩

/-- At most forty classes of order ninety-six have a symmetric quotient
with kernel of order four. -/
theorem gWith_symmetric_four_kernel_four_le_forty :
    gWith (ExtensionOfKernelOrder 4 (Perm (Fin 4))) 96 ≤ 40 := by
  have hC : Nat.card CyclicFourKernel = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hK : Nat.card KleinKernel = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hCbound : gWith (fun G => Nonempty (GroupExtension CyclicFourKernel G SymmetricFour)) 96 ≤ 20 := by
    rw [← card_cyclicFourLiftIndex]
    exact gWith_two_three_four_extension_le hC (fun n m => mul_comm n m)
      twoPermutation_sq threePermutation_cube two_mul_threePermutation_fourth
      symmetric_four_two_three_generates cyclicFourLiftData cyclic_four_lift_data_cover
  obtain ⟨model, hmodel⟩ := klein_two_three_four_lift_cover
  have hKbound : gWith (fun G => Nonempty (GroupExtension KleinKernel G SymmetricFour)) 96 ≤ 20 := by
    have h := gWith_two_three_four_extension_le hK (fun n m => mul_comm n m)
      twoPermutation_sq threePermutation_cube two_mul_threePermutation_fourth
      symmetric_four_two_three_generates model hmodel
    exact h.trans (by rw [Nat.card_fin]; decide)
  have hcount := gWith_by_kernel_le
    (fun N E => Nonempty (GroupExtension N E SymmetricFour)) 4 96 20 ?_ ?_
  · change gWith (fun E : FiniteGrp.{0} => ∃ N : FiniteGrp.{0}, Nat.card N = 4 ∧
        Nonempty (GroupExtension N E SymmetricFour)) 96 ≤ 40
    simpa only [g_four, Nat.reduceMul] using hcount
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    rcases order_four_models N hN with h | h <;> obtain ⟨e⟩ := h
    · exact (gWith_symmetric_four_extension_le_of_kernelEquiv e).trans hCbound
    · exact (gWith_symmetric_four_extension_le_of_kernelEquiv e).trans hKbound

/-- info: 'Erdos1160.gWith_symmetric_four_kernel_four_le_forty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_symmetric_four_kernel_four_le_forty

end Erdos1160
