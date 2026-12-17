module

public import Erdos1160.BinaryCoreCentralizerExtension
import all Erdos1160.BinaryCoreCentralizerKernel
import all Erdos1160.BinaryCoreCentralizerAction
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.SelfCentralizingOddHall

/-! # The faithful representation of the actual quotient by its odd abelian kernel -/

public section

namespace Erdos1160

/-- Only the actual conjugation image on the centralizer needs a supplementary permutation representation. -/
theorem exists_odd_center_detected_image {G : Type} [Group G] [Finite G] (P : Sylow 2 G) {e : ℕ}
    (j : (MulAut.conjNormal (H := binaryCoreCentralizerImage P)).range →* Equiv.Perm (Fin e))
    (hj : Function.Injective j) :
    let K := P.normalCore
    let W := binaryCoreCentralizerImage P
    let N := Subgroup.center W
    ∃ T : Subgroup (MulAut (Multiplicative (Fin (Group.rank K) → ZMod 2)) × Equiv.Perm (Fin e)),
      Odd (Nat.card N) ∧ Nonempty (GroupExtension N (G ⧸ K) T) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  let N := Subgroup.center W
  let c := MulAut.conjNormal (H := W)
  have hK := P.isPGroup'.to_le P.normalCore_le
  obtain ⟨φ,hφ⟩ := exists_binary_core_outer_kernel P
  let ψ := outerFrattiniAction K hK
  let : Finite (MulAut K) := Finite.of_injective (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  obtain ⟨hker,ho⟩ := ker_binary_reduction_prod_conjugation W φ hφ ψ (isPGroup_ker_outerFrattiniAction hK)
    (fun A hA hp => by let : A.Normal := hA; exact normal_pgroup_eq_bot_sylowCore_quotient P A hp)
  obtain ⟨z⟩ := frattini_binary_coordinates hK
  let f := ψ.comp φ
  let F := ((MulAut.congr z).toMonoidHom.comp f).prod (j.comp c.rangeRestrict)
  have hsame : F.ker = (f.prod c).ker := by
    ext x
    change ((MulAut.congr z (f x), j (c.rangeRestrict x)) = 1) ↔ (f x,c x) = 1
    constructor
    · intro h
      refine Prod.ext ((MulAut.congr z).injective ((congrArg Prod.fst h).trans (map_one _).symm)) ?_
      exact congrArg Subtype.val (hj ((congrArg Prod.snd h).trans (map_one j).symm))
    · intro h
      refine Prod.ext ?_ ?_
      · change MulAut.congr z (f x) = 1
        rw [show f x = 1 from congrArg Prod.fst h,map_one]
      · change j (c.rangeRestrict x) = 1
        rw [show c.rangeRestrict x = 1 from Subtype.ext (congrArg Prod.snd h),map_one]
  have hN : F.ker = N.map W.subtype := hsame.trans hker
  let u : N ≃* F.ker := (N.equivMapOfInjective W.subtype W.subtype_injective).trans (MulEquiv.subgroupCongr hN.symm)
  refine ⟨F.range,?_,⟨changeKernel u (extensionOfQuotient F.ker (QuotientGroup.quotientKerEquivRange F))⟩⟩
  change Odd (Nat.card N)
  rw [Nat.card_congr u.toEquiv, hsame]
  exact ho

/-- The conjugation image acts regularly in degree at most the index of the center of the normal subgroup. -/
theorem exists_small_degree_conjugation {D : Type} [Group D] [Finite D] (W : Subgroup D) [W.Normal] :
    ∃ e ≤ Nat.card D / Nat.card (Subgroup.center W),
      ∃ j : (MulAut.conjNormal (H := W)).range →* Equiv.Perm (Fin e), Function.Injective j := by
  let N := Subgroup.center W
  let M := N.map W.subtype
  let c := MulAut.conjNormal (H := W)
  have hM : M ≤ c.ker := by
    rw [show c.ker = Subgroup.centralizer (W : Set D) from conjNormal_ker_eq_centralizer W]
    rintro _ ⟨x,hx,rfl⟩
    exact Subgroup.mem_centralizer_iff.mpr (fun y hy =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hx (⟨y,hy⟩ : W)))
  let C := c.range
  let : Finite C := Finite.of_surjective _ c.rangeRestrict_surjective
  let z := Finite.equivFin C
  let u := MulAction.toPermHom C C
  refine ⟨Nat.card C,?_,z.permCongrHom.toMonoidHom.comp u,z.permCongrHom.injective.comp ?_⟩
  · change Nat.card c.range ≤ _
    rw [← Subgroup.index_ker]
    apply (Subgroup.index_antitone hM).trans_eq
    rw [Subgroup.index_eq_card_div,show Nat.card M = Nat.card N from Subgroup.card_map_of_injective W.subtype_injective]
  · intro x y h
    have hh := congrArg (fun g : Equiv.Perm C => g 1) h
    change x * 1 = y * 1 at hh
    simpa using hh

/-- The conjugation image on a central subgroup is trivial and acts faithfully on the empty set. -/
theorem exists_degree_zero_conjugation_of_central {D : Type} [Group D] (W : Subgroup D) [W.Normal]
    (hc : W ≤ Subgroup.center D) :
    ∃ j : (MulAut.conjNormal (H := W)).range →* Equiv.Perm (Fin 0), Function.Injective j := by
  let c := MulAut.conjNormal (H := W)
  have h (x : D) : c x = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [show c.ker = Subgroup.centralizer (W : Set D) from conjNormal_ker_eq_centralizer W]
    exact Subgroup.mem_centralizer_iff.mpr (fun y hy => (Subgroup.mem_center_iff.mp (hc hy) x).symm)
  have hsub : Subsingleton c.range := ⟨by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    exact Subtype.ext ((h x).trans (h y).symm)⟩
  exact ⟨1,fun _ _ _ => hsub.elim ..⟩

end Erdos1160

/-- info: 'Erdos1160.exists_odd_center_detected_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_center_detected_image
