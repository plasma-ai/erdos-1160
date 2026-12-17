module

public import Erdos1160.BinaryCentralizerRadicalCenter
import all Erdos1160.BinaryCoreCentralizerAction
import Erdos1160.CharacteristicAutomorphismKernel
import Erdos1160.NormalNilpotentPrime
import Erdos1160.SelfCentralizingOddHall

/-! # The joint action on the odd subgroup and the radical-free centralizer quotient -/

public section

namespace Erdos1160

/-- A supplementary action with central kernel on the outer action kernel
retains that kernel after binary Frattini reduction. -/
private theorem ker_binary_reduction_prod_of_central_intersection
    {D A B E : Type} [Group D] [Finite D] [Group A] [Group B] [Group E]
    (φ : D →* A) (ψ : A →* B) [Finite ψ.ker] (hp : IsPGroup 2 ψ.ker)
    (f : D →* E) (Z : Subgroup D) (hZ : φ.ker ⊓ f.ker = Z)
    (hc : f.ker ≤ Subgroup.centralizer (Z : Set D))
    (hcore : ∀ N : Subgroup D, N.Normal → IsPGroup 2 N → N = ⊥) :
    ((ψ.comp φ).prod f).ker = Z := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let u := (ψ.comp φ).prod f
  let j : u.ker →* ψ.ker := (φ.comp u.ker.subtype).codRestrict ψ.ker (fun x =>
    congrArg Prod.fst (MonoidHom.mem_ker.mp x.property))
  have hf (x : u.ker) : x.val ∈ f.ker := congrArg Prod.snd (MonoidHom.mem_ker.mp x.property)
  let : Group.IsNilpotent ψ.ker := hp.isNilpotent
  let : Group.IsNilpotent u.ker := Subgroup.isNilpotent_of_ker_le_center j (by
    intro x hx
    have hxφ : x.val ∈ φ.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hxZ : x.val ∈ Z := hZ ▸ (show x.val ∈ φ.ker ⊓ f.ker from ⟨hxφ, hf x⟩)
    exact Subgroup.mem_center_iff.mpr (fun y =>
      Subtype.ext ((hc (hf y)) x.val hxZ).symm))
  have ho := not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot u.ker hcore
  have hj (x : u.ker) : j x = 1 := by
    obtain ⟨s, hs⟩ := isPGroup_iff_pow_pow_eq_one.mp hp (j x)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right s)
      ((orderOf_map_dvd j x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_of_pow_eq_one hs))
  change u.ker = Z
  apply le_antisymm
  · intro x hx
    have hxφ : x ∈ φ.ker := congrArg Subtype.val (hj ⟨x, hx⟩)
    exact hZ ▸ (show x ∈ φ.ker ⊓ f.ker from ⟨hxφ, hf ⟨x, hx⟩⟩)
  · intro x hx
    rw [← hZ] at hx
    apply MonoidHom.mem_ker.mpr
    exact Prod.ext (by change ψ (φ x) = 1; rw [MonoidHom.mem_ker.mp hx.1, map_one])
      (MonoidHom.mem_ker.mp hx.2)

private theorem exists_odd_subgroup_and_centralizer_quotient_action {D : Type} [Group D] [Finite D]
    (W : Subgroup D) [W.Normal] (H : Subgroup W) [H.Characteristic]
    (hrad : let C := Subgroup.centralizer (H : Set W)
      (solvableRadical C).map C.subtype = (Subgroup.center H).map H.subtype) :
    let C := Subgroup.centralizer (H : Set W)
    let Z := ((Subgroup.center H).map H.subtype).map W.subtype
    ∃ f : D →* MulAut H × MulAut (C ⧸ solvableRadical C),
      W ⊓ f.ker = Z ∧ f.ker ≤ Subgroup.centralizer (Z : Set D) := by
  let C := Subgroup.centralizer (H : Set W)
  let R := solvableRadical C
  let L := C ⧸ R
  let Z := ((Subgroup.center H).map H.subtype).map W.subtype
  let : C.Characteristic := inferInstanceAs (Subgroup.centralizer (H : Set W)).Characteristic
  let cW := MulAut.conjNormal (H := W)
  let cH := (MulAut.characteristic H).comp cW
  let cC := (MulAut.characteristic C).comp cW
  let cL := ((MonoidHom.snd (MulAut R) (MulAut L)).comp (characteristicSubgroupQuotientMulAut R)).comp cC
  let f := cH.prod cL
  have hH (w : W) : cH w = MulAut.conjNormal (H := H) w := by
    apply MulEquiv.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hL (w : C) : cL (w : W) = MulAut.conj (QuotientGroup.mk' R w) := by
    apply MulEquiv.ext
    intro z
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective R z
    change QuotientGroup.mk' R (w * v * w⁻¹) = _
    simp only [map_mul, map_inv, MulAut.conj_apply]
  have hcenter : Subgroup.center L = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup C _ inferInstance inferInstance
  refine ⟨f, le_antisymm ?_ ?_, ?_⟩
  · intro x hx
    let w : W := ⟨x, hx.1⟩
    have hf : f x = 1 := MonoidHom.mem_ker.mp hx.2
    have hw : w ∈ C := by
      change w ∈ Subgroup.centralizer (H : Set W)
      rw [← conjNormal_ker_eq_centralizer H]
      apply MonoidHom.mem_ker.mpr
      rw [← hH w]
      exact congrArg Prod.fst hf
    let v : C := ⟨w, hw⟩
    have hfL : MulAut.conj (QuotientGroup.mk' R v) = 1 := (hL v).symm.trans (congrArg Prod.snd hf)
    have hz : QuotientGroup.mk' R v ∈ Subgroup.center L := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      have he := DFunLike.congr_fun hfL y
      change (QuotientGroup.mk' R v) * y * (QuotientGroup.mk' R v)⁻¹ = y at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    rw [hcenter] at hz
    have hvR : v ∈ R := QuotientGroup.eq_one_iff v |>.mp (Subgroup.mem_bot.mp hz)
    have hwZ : w ∈ R.map C.subtype := ⟨v, hvR, rfl⟩
    exact ⟨w, hrad ▸ hwZ, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hrad] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨(v : W).property, MonoidHom.mem_ker.mpr (Prod.ext ?_ ?_)⟩
    · change cH (v : W) = 1
      rw [hH (v : W)]
      apply MonoidHom.mem_ker.mp
      rw [conjNormal_ker_eq_centralizer]
      exact v.property
    · have hv' : QuotientGroup.mk' R v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
      change cL (v : W) = 1
      rw [hL v, hv', map_one]
  · intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
    have hfix := DFunLike.congr_fun (congrArg Prod.fst (MonoidHom.mem_ker.mp hx)) a
    have h : x * (a : D) * x⁻¹ = a := congrArg (fun v : H => (v : D)) hfix
    exact (mul_inv_eq_iff_eq_mul.mp h).symm

/-- The binary action and the actions on the odd subgroup and the radical-free quotient
have kernel exactly the image of the odd subgroup center. -/
theorem exists_binary_core_joint_odd_action_with_exact_kernel {G : Type} [Group G] [Finite G]
    (P : Sylow 2 G) :
    let K := P.normalCore
    let W := binaryCoreCentralizerImage P
    ∃ H : Subgroup W, H.Characteristic ∧ H ≤ solvableRadical W ∧ Odd (Nat.card H) ∧
      let C := Subgroup.centralizer (H : Set W)
      ∃ F : (G ⧸ K) →* MulAut (Multiplicative (Fin (Group.rank K) → ZMod 2)) ×
          (MulAut H × MulAut (C ⧸ solvableRadical C)),
        F.ker = ((Subgroup.center H).map H.subtype).map W.subtype := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := P.normalCore
  let W := binaryCoreCentralizerImage P
  obtain ⟨H, hchar, hrad, ho, hC, _⟩ := exists_binaryCoreCentralizer_radical_kernel_eq_center P
  let : H.Characteristic := hchar
  let C := Subgroup.centralizer (H : Set W)
  let Z := ((Subgroup.center H).map H.subtype).map W.subtype
  obtain ⟨f, hf, hfc⟩ := exists_odd_subgroup_and_centralizer_quotient_action W H hC
  have hK := P.isPGroup'.to_le P.normalCore_le
  obtain ⟨φ, hφ⟩ := exists_binary_core_outer_kernel P
  let ψ := outerFrattiniAction K hK
  let : Finite (MulAut K) := Finite.of_injective (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  have hcore (A : Subgroup (G ⧸ K)) (hA : A.Normal) (hAp : IsPGroup 2 A) : A = ⊥ := by
    let : A.Normal := hA
    exact normal_pgroup_eq_bot_sylowCore_quotient P A hAp
  have hker := ker_binary_reduction_prod_of_central_intersection φ ψ (isPGroup_ker_outerFrattiniAction hK)
    f Z (by rwa [hφ]) hfc hcore
  obtain ⟨e⟩ := frattini_binary_coordinates hK
  let j := (MulAut.congr e).prodCongr (MulEquiv.refl (MulAut H × MulAut (C ⧸ solvableRadical C)))
  refine ⟨H, hchar, hrad, ho, j.toMonoidHom.comp ((ψ.comp φ).prod f), ?_⟩
  rw [MonoidHom.ker_comp_of_injective _ _ j.injective]
  exact hker

end Erdos1160

/-- info: 'Erdos1160.exists_binary_core_joint_odd_action_with_exact_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_core_joint_odd_action_with_exact_kernel
