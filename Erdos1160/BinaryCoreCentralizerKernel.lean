module

public import Erdos1160.BinaryCoreCentralizerAction
import all Erdos1160.BinaryCoreCentralizerAction
import Erdos1160.NormalNilpotentPrime
import Erdos1160.SelfCentralizingOddHall

/-! # The exact odd central kernel of the joint conjugation action -/

public section

namespace Erdos1160

/-- Passing through a binary kernel loses exactly the center of the first kernel when its conjugation action is retained. -/
private theorem ker_binary_reduction_prod_conjugation {D A B : Type} [Group D] [Finite D]
    [Group A] [Group B] (W : Subgroup D) [W.Normal] (φ : D →* A) (hφ : φ.ker = W)
    (ψ : A →* B) [Finite ψ.ker] (hp : IsPGroup 2 ψ.ker)
    (hcore : ∀ N : Subgroup D, N.Normal → IsPGroup 2 N → N = ⊥) :
    let u := (ψ.comp φ).prod (MulAut.conjNormal (H := W))
    u.ker = (Subgroup.center W).map W.subtype ∧ Odd (Nat.card u.ker) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let c := MulAut.conjNormal (H := W)
  let u := (ψ.comp φ).prod c
  let j : u.ker →* ψ.ker := (φ.comp u.ker.subtype).codRestrict ψ.ker (fun x =>
    congrArg Prod.fst (MonoidHom.mem_ker.mp x.property))
  have huC : u.ker ≤ Subgroup.centralizer (W : Set D) := by
    rw [← conjNormal_ker_eq_centralizer W]
    intro x hx
    exact congrArg Prod.snd (MonoidHom.mem_ker.mp hx)
  let : Group.IsNilpotent ψ.ker := hp.isNilpotent
  let : Group.IsNilpotent u.ker := Subgroup.isNilpotent_of_ker_le_center j (by
    intro x hx
    have hW : x.val ∈ W := hφ ▸ (show x.val ∈ φ.ker from congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    exact Subgroup.mem_center_iff.mpr (fun y => Subtype.ext ((huC y.property) x hW).symm))
  have ho := not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot u.ker hcore
  have hj (x : u.ker) : j x = 1 := by
    obtain ⟨s,hs⟩ := isPGroup_iff_pow_pow_eq_one.mp hp (j x)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right s)
      ((orderOf_map_dvd j x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_of_pow_eq_one hs))
  refine ⟨le_antisymm ?_ ?_, Nat.not_even_iff_odd.mp (fun hn => ho (even_iff_two_dvd.mp hn))⟩
  · intro x hx
    have hw : x ∈ W := hφ ▸ (show x ∈ φ.ker from congrArg Subtype.val (hj ⟨x,hx⟩))
    exact ⟨⟨x,hw⟩, Subgroup.mem_center_iff.mpr (fun y =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp (huC hx) y y.property)),rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    have hwφ : φ w = 1 := MonoidHom.mem_ker.mp (hφ.symm ▸ w.property)
    have hwc : w.val ∈ c.ker := by
      rw [show c.ker = Subgroup.centralizer (W : Set D) from conjNormal_ker_eq_centralizer W]
      exact Subgroup.mem_centralizer_iff.mpr (fun y hy =>
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hw (⟨y,hy⟩ : W)))
    apply MonoidHom.mem_ker.mpr
    exact Prod.ext (by change ψ (φ w) = 1; rw [hwφ,map_one]) (MonoidHom.mem_ker.mp hwc)

/-- The combination of both actual conjugation actions has odd kernel equal to the center of the centralizer image. -/
theorem exists_binary_core_joint_action_with_exact_kernel {G : Type} [Group G] [Finite G] (P : Sylow 2 G) :
    let K := P.normalCore
    let W := binaryCoreCentralizerImage P
    ∃ F : (G ⧸ K) →* MulAut (K ⧸ frattini K) × MulAut W,
      F.ker = (Subgroup.center W).map W.subtype ∧ Odd (Nat.card F.ker) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  have hK := P.isPGroup'.to_le P.normalCore_le
  obtain ⟨φ,hφ⟩ := exists_binary_core_outer_kernel P
  let ψ := outerFrattiniAction K hK
  let : Finite (MulAut K) := Finite.of_injective (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  refine ⟨(ψ.comp φ).prod (MulAut.conjNormal (H := W)),?_⟩
  exact ker_binary_reduction_prod_conjugation W φ hφ ψ (isPGroup_ker_outerFrattiniAction hK)
    (fun N hN hp => by
      let : N.Normal := hN
      exact normal_pgroup_eq_bot_sylowCore_quotient P N hp)

end Erdos1160

/-- info: 'Erdos1160.exists_binary_core_joint_action_with_exact_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_core_joint_action_with_exact_kernel
