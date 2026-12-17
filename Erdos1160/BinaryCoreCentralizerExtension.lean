module

public import Erdos1160.BinaryCoreCentralizerKernel
public import Erdos1160.BinaryCoreCentralizerLiftCost
import Erdos1160.GroupExtensionKernelCount

/-! # The actual odd abelian extension left by the two conjugation actions -/

public section

namespace Erdos1160

/-- The binary-core quotient is an extension of a subgroup of the two automorphism groups by the odd center of its centralizer image. -/
theorem exists_binary_core_centralizer_extension {G : Type} [Group G] [Finite G] (P : Sylow 2 G) :
    let K := P.normalCore
    let W := binaryCoreCentralizerImage P
    let N := Subgroup.center W
    ∃ T : Subgroup (MulAut (K ⧸ frattini K) × MulAut W), Odd (Nat.card N) ∧
      Nonempty (GroupExtension N (G ⧸ K) T) := by
  obtain ⟨F,hF,ho⟩ := exists_binary_core_joint_action_with_exact_kernel P
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  let e : N ≃* F.ker := (N.equivMapOfInjective W.subtype W.subtype_injective).trans
    (MulEquiv.subgroupCongr hF.symm)
  refine ⟨F.range,?_,⟨changeKernel e (extensionOfQuotient F.ker (QuotientGroup.quotientKerEquivRange F))⟩⟩
  change Odd (Nat.card N)
  rw [Nat.card_congr e.toEquiv]
  exact ho

end Erdos1160

/-- info: 'Erdos1160.exists_binary_core_centralizer_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_core_centralizer_extension
