module

public import Erdos1160.Classes
public import Erdos1160.ExponentTwoFreeGroupIndex
public import Erdos1160.ExponentTwoLayerChainCoverage
public import Erdos1160.ExponentTwoLayerInitialRank
public import Erdos1160.RankTwoGroup

/-!
# Bound 2-group classes of a given rank using normal relation kernels
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private abbrev RankKernels (d t : ℕ) :=
  {N : Subgroup (FreeGroup (Fin d)) //
    N.Normal ∧ N ≤ exponentTwoLayer ⊤ ∧ N.relIndex (exponentTwoLayer ⊤) = 2 ^ t}

private theorem exists_rank_presentation (d t : ℕ) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ (d + t)) (hr : Group.rank G = d) :
    ∃ f : FreeGroup (Fin d) →* G, Function.Surjective f ∧
      f.ker ≤ exponentTwoLayer ⊤ ∧ f.ker.relIndex (exponentTwoLayer ⊤) = 2 ^ t := by
  let F := FreeGroup (Fin d)
  let R := exponentTwoLayer (⊤ : Subgroup F)
  let Q := exponentTwoLayer (⊤ : Subgroup G)
  have hR : R.index = 2 ^ d := exponentTwoLayer_freeGroup_index d
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 G := IsPGroup.of_card hG
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
  let e : S ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS, hr])
  let x : Fin d → G := Subtype.val ∘ e.symm
  have hx : closure (Set.range x) = ⊤ := by
    change closure (Set.range ((Subtype.val : S → G) ∘ e.symm)) = ⊤
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe, hgen]
  let f : F →* G := FreeGroup.lift x
  have hf : Function.Surjective f := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hx
  let q := (QuotientGroup.mk' Q).comp f
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective Q).comp hf
  have hsq (y : G ⧸ Q) : y ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Q y
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (square_mem_exponentTwoLayer (mem_top a))
  have hcomm (a b : G ⧸ Q) : Commute a b := by
    have hinv (z : G ⧸ Q) : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hsq z)
    show a * b = b * a
    rw [← hinv (a * b), mul_inv_rev, hinv a, hinv b]
  have hRq : R ≤ q.ker := exponentTwoLayer_top_le_ker q
    (fun a b => hcomm (q a) (q b)) (fun a => hsq (q a))
  have hqindex : q.ker.index = 2 ^ d := by
    rw [index_ker, MonoidHom.range_eq_top.mpr hq, Nat.card_congr (Subgroup.topEquiv.toEquiv)]
    exact (index_exponentTwoLayer_top_of_isPGroup hp).trans (congrArg (fun n => 2 ^ n) hr)
  have hReq : R = q.ker := eq_of_index_dvd_index hRq (by rw [hR, hqindex])
  have hNR : f.ker ≤ R := by
    rw [hReq]
    intro a ha
    rw [MonoidHom.mem_ker] at ha ⊢
    change (QuotientGroup.mk' Q) (f a) = 1
    rw [ha, map_one]
  let iso := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hindex : f.ker.index = 2 ^ (d + t) := (Nat.card_congr iso.toEquiv).trans hG
  have hrel : f.ker.relIndex R = 2 ^ t := by
    have h := relIndex_mul_index hNR
    rw [hR, hindex, pow_add, mul_comm (2 ^ d)] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos d) h
  exact ⟨f, hf, hNR, hrel⟩

private theorem rank_classes_le_relation_kernels (d t : ℕ) [Finite (RankKernels d t)] :
    gWith (fun G => Group.rank G = d) (2 ^ (d + t)) ≤ Nat.card (RankKernels d t) := by
  classical
  let F := FreeGroup (Fin d)
  let code (N : RankKernels d t) := by
    let : N.1.Normal := N.2.1
    have hindex : N.1.index = 2 ^ (d + t) := by
      rw [← relIndex_mul_index N.2.2.1, N.2.2.2, exponentTwoLayer_freeGroup_index d, pow_add, mul_comm]
    let : Finite (F ⧸ N.1) := Nat.finite_of_card_ne_zero (by
      change N.1.index ≠ 0
      rw [hindex]
      positivity)
    exact cls (FiniteGrp.of (F ⧸ N.1))
  have hcover : classesWith (fun G => Group.rank G = d) (2 ^ (d + t)) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hr⟩, rfl⟩
    obtain ⟨f, hf, hNR, hrel⟩ := exists_rank_presentation d t G hG hr
    refine ⟨⟨f.ker, inferInstance, hNR, hrel⟩, (cls_eq_iff _ _).mpr ⟨?_⟩⟩
    exact QuotientGroup.quotientKerEquivOfSurjective f hf
  exact (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
    (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)

abbrev RankLayerKernels (d k s : ℕ) :=
  let R : Subgroup (FreeGroup (Fin d)) := exponentTwoLayer ⊤
  {N : Subgroup (FreeGroup (Fin d)) //
    N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ (k + s) ∧
      (N ⊔ exponentTwoLayer R).relIndex R = 2 ^ k}

/-- Count groups of rank `d` and third lower exponent-two layer of order
`2 ^ s` by relation kernels with the corresponding layer indices. -/
theorem rank_two_group_classes_layer_le_relation_kernels (d k s : ℕ)
    [Finite (RankLayerKernels d k s)] :
    gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s)
      (2 ^ (d + k + s)) ≤ Nat.card (RankLayerKernels d k s) := by
  classical
  let F := FreeGroup (Fin d)
  let R : Subgroup F := exponentTwoLayer ⊤
  let code (N : RankLayerKernels d k s) := by
    let : N.1.Normal := N.2.1
    have hindex : N.1.index = 2 ^ (d + k + s) := by
      rw [← relIndex_mul_index N.2.2.1, N.2.2.2.1, exponentTwoLayer_freeGroup_index d,
        add_assoc, pow_add 2 d (k + s), mul_comm]
    let : Finite (F ⧸ N.1) := Nat.finite_of_card_ne_zero (by
      change N.1.index ≠ 0
      rw [hindex]
      positivity)
    exact cls (FiniteGrp.of (F ⧸ N.1))
  have hcover :
      classesWith (fun G => Group.rank G = d ∧
        Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s)
        (2 ^ (d + k + s)) ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hr, hs⟩, rfl⟩
    obtain ⟨f, hf, hNR, hrel⟩ := exists_rank_presentation d (k + s) G
      (by simpa only [← add_assoc] using hG) hr
    let M : Subgroup F := f.ker ⊔ exponentTwoLayer R
    have hNM : f.ker ≤ M := le_sup_left
    have hMR : M ≤ R := sup_le hNR (exponentTwoLayer_le R)
    have hRmap : R.map f = exponentTwoLayer (⊤ : Subgroup G) := by
      change (exponentTwoLayer (⊤ : Subgroup F)).map f = _
      rw [exponentTwoLayer_map ⊤ f hf, map_top_of_surjective f hf]
    have hmap : M.map f = exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) := by
      change (f.ker ⊔ exponentTwoLayer R).map f = _
      rw [Subgroup.map_sup, map_ker_self, bot_sup_eq, exponentTwoLayer_map R f hf, hRmap]
    have hNMrel : f.ker.relIndex M = 2 ^ s := by
      rw [relIndex_ker, hmap, hs]
    have hMrel : M.relIndex R = 2 ^ k := by
      have h := relIndex_mul_relIndex f.ker M R hNM hMR
      rw [hNMrel, hrel, add_comm k s, pow_add] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) h
    refine ⟨⟨f.ker, inferInstance, hNR, hrel, hMrel⟩, (cls_eq_iff _ _).mpr ⟨?_⟩⟩
    exact QuotientGroup.quotientKerEquivOfSurjective f hf
  exact (Set.ncard_le_ncard hcover (Set.finite_range code)).trans
    (by simpa only [Nat.card_coe_set_eq] using Finite.card_range_le code)

/-- Count the classes of groups of order `2 ^ (d + t)` generated by exactly
`d` elements by the possible normal relation kernels. -/
theorem rank_two_group_classes_le (d t : ℕ) :
    gWith (fun G => Group.rank G = d) (2 ^ (d + t)) ≤
      4 ^ t * 2 ^ ((d + 1).choose 2 * t + d * (t ^ 2 - t) / 2) := by
  let F := FreeGroup (Fin d)
  let R := exponentTwoLayer (⊤ : Subgroup F)
  let x : Fin d → F := FreeGroup.of
  have hx : closure (Set.range x) = ⊤ := FreeGroup.closure_range_of (Fin d)
  have hR : R.index = 2 ^ d := exponentTwoLayer_freeGroup_index d
  let : Finite (RankKernels d t) := finite_exponentTwoNormalKernels R hR t
  have hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ (d + 1).choose 2 := by
    simpa only [Nat.card_fin] using exponentTwoLayerInitial_finrank_le x hx
  have hcount := card_exponentTwoNormalKernels_le x hx R le_rfl hR ((d + 1).choose 2) hmu t
  exact (rank_classes_le_relation_kernels d t).trans (by simpa only [Nat.card_fin] using hcount)

end Erdos1160

/-- info: 'Erdos1160.rank_two_group_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_group_classes_le

/-- info: 'Erdos1160.rank_two_group_classes_layer_le_relation_kernels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_group_classes_layer_le_relation_kernels
