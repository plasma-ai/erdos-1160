module

public import Erdos1160.HigmanInvariantKernelCount
public import Erdos1160.NormalPrime
public import Erdos1160.NormalSylowTwoKernelCount
public import Mathlib.GroupTheory.Rank
import Erdos1160.BinaryTernaryMovingUniform
import Erdos1160.BinaryTernaryRotationConjugacy
import Erdos1160.FrattiniActionConjugacy
import Erdos1160.FrattiniCoordinates
import Erdos1160.FrattiniQuotientStructure
import all Erdos1160.HigmanExtension
import Erdos1160.HigmanInvariantKernelEigenspaceBound
import Erdos1160.HigmanTernaryQuadraticSpectralBound
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OddPartThreeCore
import all Erdos1160.PrimeActionConjugacy
import Erdos1160.TrivialThreeAction

/-!
# Invariant quadratic kernels for split groups of odd part three

Once the action on the binary Frattini quotient is fixed, a spanning
quadratic kernel determines at most one split group class.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- A split Higman model whose chosen generator acts by `A` on the first coordinate. -/
def HasNormalizedQuadraticThreeModel (z : CyclicPrime 3) (A : AddAut (Fin d → ZMod 2))
    (k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ b : Idx d → Fin k → ZMod 2, Spans b ∧ ∃ φ : CyclicPrime 3 →* MulAut (HG b),
    (∀ x : HG b, (φ z x).v = A x.v) ∧ Nonempty (G ≃* HG b ⋊[φ] CyclicPrime 3)

private theorem coefficient_ker_invariant_of_action {b : Idx d → Fin k → ZMod 2}
    (hb : Spans b) (A : AddAut (Fin d → ZMod 2)) (a : MulAut (HG b))
    (ha : ∀ x : HG b, (a x).v = A x.v) :
    (coefficientLinearMap b).ker.map (quadraticCoordinateEquiv A).toLinearMap =
      (coefficientLinearMap b).ker := by
  let W := Fin k → ZMod 2
  have hv (w : W) : (a ⟨0, w⟩).v = 0 := (ha _).trans (map_zero A)
  let B : W →+ W := AddMonoidHom.mk' (fun w => (a ⟨0, w⟩).w) (by
    intro w w'
    have h := congrArg (fun x : HG b => x.w) (congrArg a (mk_zero_mul b w w'))
    simpa only [map_mul, mul_w, hv, beta_zero_left, add_zero] using h.symm)
  have hB : Function.Injective B := by
    intro w w' h
    exact congrArg (fun x : HG b => x.w) (a.injective (HG.ext ((hv w).trans (hv w').symm) h))
  let E := LinearEquiv.ofBijective (B.toZModLinearMap 2) ⟨hB, Finite.surjective_of_injective hB⟩
  have hquad (v : Fin d → ZMod 2) : E (quad b v) = quad b (A v) := by
    change (a ⟨0, quad b v⟩).w = _
    rw [← sq_mk, map_pow, sq_w, ha]
  let f := coefficientLinearMap b
  let U := quadraticCoordinateEquiv A
  have hEq : E.toLinearMap.comp f = f.comp U.toLinearMap := by
    apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
    intro v
    change E (coefficientLinearMap b (quadraticCoordinates v)) =
      coefficientLinearMap b (quadraticCoordinateEquiv A (quadraticCoordinates v))
    rw [quadraticCoordinateEquiv_apply, coefficientLinearMap_quadraticCoordinates,
      coefficientLinearMap_quadraticCoordinates]
    exact hquad v
  exact (exists_linearEquiv_lift_iff f ((coefficientLinearMap_surjective_iff b).mpr hb) U).mp
    ⟨E, fun x => LinearMap.congr_fun hEq x⟩

private theorem exists_higman_mulEquiv_preserving_first_of_coefficient_ker_eq
    {b c : Idx d → Fin k → ZMod 2} (hb : Spans b) (hc : Spans c)
    (hker : (coefficientLinearMap b).ker = (coefficientLinearMap c).ker) :
    ∃ e : HG b ≃* HG c, ∀ x : HG b, (e x).v = x.v := by
  obtain ⟨B, hB⟩ := exists_linearEquiv_of_same_kernel (coefficientLinearMap b) (coefficientLinearMap c)
    ((coefficientLinearMap_surjective_iff b).mpr hb) ((coefficientLinearMap_surjective_iff c).mpr hc) hker
  have hcoeff (p : Idx d) : B (b p) = c p := by
    simpa only [coefficientLinearMap_on_single] using hB (Pi.single p 1)
  have hbeta (v w : Fin d → ZMod 2) : B (beta b v w) = beta c v w := by
    have he (e : Idx d → Fin k → ZMod 2) : beta e v w = ∑ p : Idx d, (v p.1.1 * w p.1.2) • e p := by
      funext i
      simp [beta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he b, he c, map_sum]
    simp only [map_smul, hcoeff]
  let e : HG b ≃* HG c :=
    { toFun := fun x => ⟨x.v, B x.w⟩
      invFun := fun y => ⟨y.v, B.symm y.w⟩
      left_inv := fun x => HG.ext rfl (B.symm_apply_apply x.w)
      right_inv := fun y => HG.ext rfl (B.apply_symm_apply y.w)
      map_mul' := fun x y => HG.ext rfl (by simp only [mul_w, map_add, hbeta]) }
  exact ⟨e, fun _ => rfl⟩

private theorem nonempty_semidirect_mulEquiv_of_same_first_action {b : Idx d → Fin k → ZMod 2}
    (hb : Spans b) {z : CyclicPrime 3} (hz : Subgroup.zpowers z = ⊤)
    {A : AddAut (Fin d → ZMod 2)} (hA : A ≠ AddEquiv.refl _) (φ ψ : CyclicPrime 3 →* MulAut (HG b))
    (hφ : ∀ x : HG b, (φ z x).v = A x.v) (hψ : ∀ x : HG b, (ψ z x).v = A x.v) :
    Nonempty (HG b ⋊[φ] CyclicPrime 3 ≃* HG b ⋊[ψ] CyclicPrime 3) := by
  let P := HG b
  let : Finite P := Finite.of_equiv _ (equivProd b).symm
  let : Finite (MulAut P) := Finite.of_injective (fun a : MulAut P => (a : P → P))
    DFunLike.coe_injective
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP : IsPGroup 2 P := IsPGroup.of_card (card_HG b)
  let π : P →* Multiplicative (Fin d → ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd x.v
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ : frattini P = π.ker := by
    apply le_antisymm
    · rw [← exponentTwoLayer_top_eq_frattini hP]
      exact exponentTwoLayer_top_le_ker π (fun _ _ => mul_comm _ _) (fun x => by
        rw [pow_two]
        change Multiplicative.ofAdd (x.v + x.v) = Multiplicative.ofAdd 0
        congr 1
        funext i
        exact CharTwo.add_self_eq_zero _)
    · intro x hx
      have hv : x.v = 0 := MonoidHom.mem_ker.mp hx
      have hx' := (mem_square_closure_HG_iff hb x).mpr hv
      apply (Subgroup.closure_le _).mpr _ hx'
      rintro _ ⟨y, rfl⟩
      rw [← exponentTwoLayer_top_eq_frattini hP]
      exact square_mem_exponentTwoLayer (Subgroup.mem_top y)
  let f := frattiniQuotientMulAut P
  have hf : f (φ z) = f (ψ z) := by
    apply MulEquiv.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) q
    change f (φ z) (QuotientGroup.mk x) = f (ψ z) (QuotientGroup.mk x)
    rw [frattiniQuotientMulAut_apply_mk, frattiniQuotientMulAut_apply_mk, QuotientGroup.eq_iff_div_mem, hπ]
    apply MonoidHom.mem_ker.mpr
    rw [map_div, div_eq_one]
    exact congrArg Multiplicative.ofAdd ((hφ x).trans (hψ x).symm)
  have hC : Nat.card (CyclicPrime 3) = 3 := by simp [CyclicPrime]
  have hne (χ : CyclicPrime 3 →* MulAut P) (hχ : ∀ x : P, (χ z x).v = A x.v) : χ ≠ 1 := by
    rintro rfl
    apply hA
    apply AddEquiv.ext
    intro v
    exact (hχ ⟨v, 0⟩).symm
  have hφi := injective_of_prime_card_of_ne_one hC φ (hne φ hφ)
  have hψi := injective_of_prime_card_of_ne_one hC ψ (hne ψ hψ)
  have hφcard : Nat.card φ.range = 3 := (Nat.card_congr (MonoidHom.ofInjective hφi).symm.toEquiv).trans hC
  have hψcard : Nat.card ψ.range = 3 := (Nat.card_congr (MonoidHom.ofInjective hψi).symm.toEquiv).trans hC
  have hmap (χ : CyclicPrime 3 →* MulAut P) : χ.range.map f = Subgroup.zpowers (f (χ z)) := by
    rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers, hz, Subgroup.map_top]
  have hker : ¬ 3 ∣ Nat.card f.ker := by
    obtain ⟨j, hj⟩ := (isPGroup_ker_frattiniQuotientMulAut P hP).exists_card_eq
    rw [show Nat.card f.ker = 2 ^ j from hj]
    exact fun h => (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)
  obtain ⟨a, ha⟩ := conjugate_prime_subgroups_of_map_eq f hker φ.range ψ.range hφcard hψcard
    (by rw [hmap, hmap, hf])
  apply semidirect_mulEquiv_of_conj_range_eq φ ψ a hφi hψi
  rw [MonoidHom.range_comp]
  exact ha

/-- A single prescribed nontrivial action is counted by its invariant quadratic kernels. -/
theorem normalized_quadratic_three_classes_le_invariant_kernels {z : CyclicPrime 3}
    (hz : Subgroup.zpowers z = ⊤) {A : AddAut (Fin d → ZMod 2)} (hA : A ≠ AddEquiv.refl _) (k : ℕ) :
    gWith (HasNormalizedQuadraticThreeModel z A k) (3 * 2 ^ (d + k)) ≤
      Nat.card (InvariantQuadraticKernel d k A) := by
  classical
  let X := classesWith (HasNormalizedQuadraticThreeModel z A k) (3 * 2 ^ (d + k))
  have hrep (x : X) : ∃ G : FiniteGrp.{0}, HasNormalizedQuadraticThreeModel z A k G ∧ cls G = x.val := by
    obtain ⟨G, ⟨_, hG⟩, hcls⟩ := x.property
    exact ⟨G, hG, hcls⟩
  choose G hG hcls using hrep
  choose b hb φ hφ he using hG
  have hsurj (x : X) : Function.Surjective (coefficientLinearMap (b x)) :=
    (coefficientLinearMap_surjective_iff (b x)).mpr (hb x)
  let code (x : X) : InvariantQuadraticKernel d k A :=
    ⟨(coefficientLinearMap (b x)).ker,
      coefficient_ker_invariant_of_action (hb x) A (φ x z) (hφ x),
      ⟨(coefficientLinearMap (b x)).quotKerEquivOfSurjective (hsurj x)⟩⟩
  let : Finite (InvariantQuadraticKernel d k A) := Finite.of_injective
    (fun K : InvariantQuadraticKernel d k A => (K.val : Set (Idx d → ZMod 2)))
    (SetLike.coe_injective.comp Subtype.val_injective)
  apply Nat.card_le_card_of_injective code
  intro x y hxy
  have hker := congrArg Subtype.val hxy
  obtain ⟨e, hproj⟩ := exists_higman_mulEquiv_preserving_first_of_coefficient_ker_eq (hb x) (hb y) hker
  let ψ := (MulAut.congr e).toMonoidHom.comp (φ x)
  have hψ (v : HG (b y)) : (ψ z v).v = A v.v := by
    have hv := hproj (e.symm v)
    rw [MulEquiv.apply_symm_apply] at hv
    change (e (φ x z (e.symm v))).v = _
    rw [hproj, hφ, ← hv]
  obtain ⟨u⟩ := nonempty_semidirect_mulEquiv_of_same_first_action (hb y) hz hA ψ (φ y) hψ (hφ y)
  let v := SemidirectProduct.congr' (φ₁ := φ x) e (MulEquiv.refl (CyclicPrime 3))
  have heq : Nonempty (G x ≃* G y) := ⟨(he x).some.trans (v.trans (u.trans (he y).some.symm))⟩
  exact Subtype.ext ((hcls x).symm.trans (((cls_eq_iff _ _).mpr heq).trans (hcls y)))

/-- Any cover of the nontrivial cubing actions on the binary quotient
supplies normalized models for the central elementary square kernels. -/
theorem exists_normalized_quadratic_three_model_of_action_cover
    {I : Type} {G : FiniteGrp.{0}} {n : ℕ} {z : CyclicPrime 3} (hz : Subgroup.zpowers z = ⊤)
    (hG : Nat.card G = 3 * 2 ^ n) [Fact (Nat.Prime 2)] (P : Sylow 2 G)
    (hP : (P : Subgroup G).Normal) (hS : HasCentralElementarySquares P) (h3 : ¬ HasNormalThree G)
    (A : I → AddAut (Fin (Group.rank P) → ZMod 2))
    (hcover : ∀ u : MulAut (Multiplicative (Fin (Group.rank P) → ZMod 2)), orderOf u = 3 →
      ∃ i : I, ∃ c : MulAut (Multiplicative (Fin (Group.rank P) → ZMod 2)),
        ∀ x, c (u x) = Multiplicative.ofAdd (A i (Multiplicative.toAdd (c x)))) :
    ∃ i : I, HasNormalizedQuadraticThreeModel z (A i) (n - Group.rank P) G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let d := Group.rank P
  have hp := P.isPGroup'
  have hPcard := (sylow_two_order_and_index_of_card_three_mul P hG).1
  obtain ⟨φ, ⟨e⟩⟩ := odd_part_three_split_of_normal_sylow_two P hG hP
  have hC : Nat.card (CyclicPrime 3) = 3 := by simp [CyclicPrime]
  have hzorder : orderOf z = 3 := by rw [← Nat.card_zpowers, hz, Nat.card_congr Subgroup.topEquiv.toEquiv, hC]
  have hφ := injective_of_prime_card_of_ne_one hC φ (three_action_ne_one_of_not_hasNormalThree φ e h3)
  have hσ : orderOf (φ z) = 3 := (orderOf_injective φ hφ z).trans hzorder
  let f := frattiniQuotientMulAut P
  have hσne : f (φ z) ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := (isPGroup_ker_frattiniQuotientMulAut P hp).exists_card_eq
    let x : f.ker := ⟨φ z, MonoidHom.mem_ker.mpr h⟩
    have hx : orderOf x = 3 := (Subgroup.orderOf_coe x).symm.trans hσ
    have hd := orderOf_dvd_natCard x
    rw [hx, show Nat.card f.ker = 2 ^ j from hj] at hd
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let u := MulAut.congr v (f (φ z))
  have hu3 : u ^ 3 = 1 := by
    have hpow : (φ z) ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hσ)
    change MulAut.congr v (f (φ z)) ^ 3 = 1
    rw [← map_pow, ← map_pow, hpow, map_one, map_one]
  have hu : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr hu3) with hu | hu
    · exact (hσne ((MulAut.congr v).injective ((orderOf_eq_one_iff.mp hu).trans (map_one _).symm))).elim
    · exact hu
  obtain ⟨i, c, hc⟩ := hcover u hu
  let F := Subgroup.closure (Set.range fun x : P => x ^ 2)
  let : F.Normal := Subgroup.normal_of_le_center hS.1
  obtain ⟨_, k, q, ι, _, hι, hker, hF⟩ := exists_higman_coordinates_of_squares_mem F hS.2
    (fun x => Subgroup.subset_closure ⟨x, rfl⟩)
  have hF' : F = frattini P := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨x, rfl⟩
      rw [← exponentTwoLayer_top_eq_frattini hp]
      exact square_mem_exponentTwoLayer (Subgroup.mem_top x)
    · rw [← hF, hker, ← exponentTwoLayer_top_eq_frattini hp]
      exact exponentTwoLayer_top_le_ker q (fun _ _ => mul_comm _ _) (fun x => binary_squares_eq_one (q x))
  let π := (v.trans c).toMonoidHom.comp (QuotientGroup.mk' (frattini P))
  have hπ : π.ker = frattini P := by
    ext x
    rw [MonoidHom.mem_ker]
    change (v.trans c) (QuotientGroup.mk x) = 1 ↔ _
    rw [← (v.trans c).map_one, (v.trans c).injective.eq_iff, QuotientGroup.eq_one_iff]
  have hπc (x : P) : π (φ z x) = Multiplicative.ofAdd (A i (Multiplicative.toAdd (π x))) := by
    have h := hc (v (QuotientGroup.mk x))
    change c (v (f (φ z) (v.symm (v (QuotientGroup.mk x))))) = _ at h
    rw [MulEquiv.symm_apply_apply, frattiniQuotientMulAut_apply_mk] at h
    exact h
  obtain ⟨b, w, hw, h0⟩ := exists_higman_coordinates_of_central_extension_with_projection π ι
    ((v.trans c).surjective.comp (QuotientGroup.mk'_surjective _)) hι
    (hF.trans (hF'.trans hπ.symm)) (hπ.trans hF'.symm ▸ hS.1)
  have hcard := (card_HG b).symm.trans ((Nat.card_congr w.toEquiv).trans hPcard)
  have hn : d + k = n := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hcard
  have hk : n - d = k := by omega
  have hb : Spans b := spans_of_square_closure (fun t => by
    apply (mulEquiv_mem_square_closure_iff w ⟨0, t⟩).mp
    change w ⟨0, t⟩ ∈ F
    rw [h0, ← hF]
    exact ⟨Multiplicative.ofAdd t, rfl⟩)
  let ψ := (MulAut.congr w.symm).toMonoidHom.comp φ
  have hψ (x : HG b) : (ψ z x).v = A i x.v := by
    apply Multiplicative.ofAdd.injective
    rw [← hw (ψ z x)]
    change π (w (w.symm (φ z (w x)))) = _
    simp only [MulEquiv.apply_symm_apply, hπc, hw, toAdd_ofAdd]
  change ∃ i : I, HasNormalizedQuadraticThreeModel z (A i) (n - d) G
  rw [hk]
  refine ⟨i, b, hb, ψ, hψ, ⟨e.trans ?_⟩⟩
  exact SemidirectProduct.congr' (φ₁ := φ) w.symm (MulEquiv.refl (CyclicPrime 3))

/-- At a fixed rank, use one action for each realized moving dimension. -/
theorem normal_sylow_two_central_elementary_nonnormal_three_rank_le {a d : ℕ}
    (hd : 7 ≤ d) (hda : d ≤ a) :
    gWith (fun G => HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P ∧ Group.rank P = d) G ∧
      ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      (d + 1) * 2 ^ ((a - d) * ((d + 1).choose 2 - (2 * d - 2))) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let C := CyclicPrime 3
  have hC : Nat.card C = 3 := by simp [C, CyclicPrime]
  obtain ⟨z, hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card hC)
  let V := Fin d → ZMod 2
  let L := V ≃ₗ[ZMod 2] V
  let I := {i : Fin (d + 1) // ∃ u : L, u ^ 3 = 1 ∧ u ≠ 1 ∧
    Module.finrank (ZMod 2) (ternaryMoving u) = i.val}
  let : Fintype I := Fintype.ofFinite _
  let B (i : I) : L := i.property.choose
  let A (i : I) : AddAut V := (B i).toAddEquiv
  have hB (i : I) : B i ^ 3 = 1 ∧ B i ≠ 1 ∧
      Module.finrank (ZMod 2) (ternaryMoving (B i)) = i.val.val := i.property.choose_spec
  have hA (i : I) : A i ≠ AddEquiv.refl V := by
    intro he
    apply (hB i).2.1
    exact LinearEquiv.ext fun x => congrArg (fun v : AddAut V => v x) he
  let T := binaryMulAutLinearEquiv V
  have hcover (u : MulAut (Multiplicative V)) (hu : orderOf u = 3) :
      ∃ i : I, ∃ c : MulAut (Multiplicative V),
        ∀ x, c (u x) = Multiplicative.ofAdd (A i (Multiplicative.toAdd (c x))) := by
    have hu3 : (T u) ^ 3 = 1 := by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]
    have hune : T u ≠ 1 := by
      intro he
      have hu1 : u = 1 := T.injective (he.trans (map_one _).symm)
      rw [hu1, orderOf_one] at hu
      omega
    have hm := Submodule.finrank_le (ternaryMoving (T u))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
    let i : I := ⟨⟨_, Nat.lt_succ_of_le hm⟩, T u, hu3, hune, rfl⟩
    obtain ⟨c, hc⟩ := exists_intertwiner_of_ternary_finrank_moving_eq hu3 (hB i).1
      (show Module.finrank (ZMod 2) (ternaryMoving (T u)) = _ from (hB i).2.2.symm)
    exact ⟨i, T.symm c, fun x => congrArg Multiplicative.ofAdd (hc (Multiplicative.toAdd x))⟩
  let Q (i : I) := HasNormalizedQuadraticThreeModel z (A i) (a - d)
  have hcount (i : I) : gWith (Q i) (3 * 2 ^ a) ≤
      2 ^ ((a - d) * ((d + 1).choose 2 - (2 * d - 2))) := by
    have hbound := normalized_quadratic_three_classes_le_invariant_kernels hz (hA i) (a - d)
    rw [Nat.add_sub_of_le hda] at hbound
    apply hbound.trans
    let f : L →* Multiplicative (AddAut V) :=
      { toFun := fun u => Multiplicative.ofAdd u.toAddEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hpow : Multiplicative.ofAdd (A i) ^ 3 = 1 := by
      change (f (B i)) ^ 3 = 1
      rw [← map_pow, (hB i).1, map_one]
    obtain ⟨x, hx, hmove⟩ := moving_finrank_eq_two_mul (B i) (hB i).1 (hB i).2.1
    have hfix := ternaryFixed_finrank_add_moving (B i) (hB i).1
    rw [hmove, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfix
    have hcap := card_binary_invariant_quotients_le_pow_of_eigenspace_cap
      (E := AlgebraicClosure (ZMod 2)) (quadraticCoordinateEquiv (A i))
      (finrank_ternary_quadraticEigenspace_le hd hx (A i) hpow hfix) (a - d)
    simpa only [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm d (d + 1)] using hcap
  have hQ (G : FiniteGrp.{0}) (hG : Nat.card G = 3 * 2 ^ a)
      (h : HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P ∧ Group.rank P = d) G ∧
        ¬ HasNormalPrime 3 G) : ∃ i, Q i G := by
    obtain ⟨⟨P, hP, hS, hr⟩, h3⟩ := h
    change Group.rank P = d at hr
    subst d
    exact exists_normalized_quadratic_three_model_of_action_cover hz hG P hP hS h3 A hcover
  have hI : Fintype.card I ≤ d + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
  calc
    _ ≤ ∑ i : I, gWith (Q i) (3 * 2 ^ a) := gWith_le_sum_of_order_cover Q hQ
    _ ≤ ∑ _i : I, 2 ^ ((a - d) * ((d + 1).choose 2 - (2 * d - 2))) :=
      Finset.sum_le_sum fun i _ => hcount i
    _ ≤ _ := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right _ hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.normalized_quadratic_three_classes_le_invariant_kernels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.normalized_quadratic_three_classes_le_invariant_kernels

/-- info: 'Erdos1160.Higman.exists_normalized_quadratic_three_model_of_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_normalized_quadratic_three_model_of_action_cover

/-- info: 'Erdos1160.Higman.normal_sylow_two_central_elementary_nonnormal_three_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.normal_sylow_two_central_elementary_nonnormal_three_rank_le
