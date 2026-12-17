module

public import Erdos1160.ThirdLayerCommutatorIdentities
public import Erdos1160.HigmanGroup
public import Erdos1160.RankTwoGroup

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

local notation "R" => exponentTwoLayer (⊤ : Subgroup G)
local notation "K" => exponentTwoLayer R
local notation "W" => ExponentTwoLayerSpace R

/-- A square or commutator in the first relation layer. -/
def thirdLayerUpperRelator {d : ℕ} (x : Fin d → G) (p : Idx d) : R :=
  if p.val.1 = p.val.2 then
    ⟨x p.val.1 ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩
  else
    ⟨⁅x p.val.1, x p.val.2⁆, ambient_commutator_mem_second _ _⟩

/-- The coefficient of an upper relator modulo the next relation layer. -/
def thirdLayerUpperCoefficient {d : ℕ} (x : Fin d → G) (p : Idx d) : W :=
  Additive.ofMul (QuotientGroup.mk' ((K).subgroupOf R) (thirdLayerUpperRelator x p))

private theorem upperProjection_eq_iff (a b : R) :
    QuotientGroup.mk' K (a : G) = QuotientGroup.mk' K (b : G) ↔
      QuotientGroup.mk' ((K).subgroupOf R) a = QuotientGroup.mk' ((K).subgroupOf R) b := by
  change ((a : G) : G ⧸ K) = (b : G) ↔
    (a : R ⧸ (K).subgroupOf R) = (b : R ⧸ (K).subgroupOf R)
  rw [QuotientGroup.eq_iff_div_mem, QuotientGroup.eq_iff_div_mem]
  rfl

/-- The coefficients of upper relations depend only on the images of their
generators in the top elementary quotient. -/
theorem thirdLayerUpperCoefficient_eq_of_lifts {d : ℕ} (x x' : Fin d → G)
    (hx : ∀ i, QuotientGroup.mk' R (x i) = QuotientGroup.mk' R (x' i)) :
    thirdLayerUpperCoefficient x = thirdLayerUpperCoefficient x' := by
  funext p
  apply congrArg Additive.ofMul
  apply (upperProjection_eq_iff _ _).mp
  let q := QuotientGroup.mk' K
  let u (i : Fin d) := (x' i)⁻¹ * x i
  have hu (i : Fin d) : u i ∈ R := by
    apply (QuotientGroup.eq_one_iff (u i)).mp
    change QuotientGroup.mk' R ((x' i)⁻¹ * x i) = 1
    rw [map_mul, map_inv, hx, inv_mul_cancel]
  have hcent (i : Fin d) : q (u i) ∈ center (G ⧸ K) :=
    exponentTwoLayer_quotient_central R ⟨_, hu i, rfl⟩
  have hsq (i : Fin d) : q (u i) ^ 2 = 1 :=
    exponentTwoLayer_quotient_square R ⟨_, hu i, rfl⟩
  have hcomm (i : Fin d) (g : G ⧸ K) : Commute (q (u i)) g :=
    (mem_center_iff.mp (hcent i) g).symm
  have he (i : Fin d) : q (x i) = q (x' i) * q (u i) := by
    rw [← map_mul]
    congr 1
    simp [u]
  by_cases hp : p.val.1 = p.val.2
  · change q ((thirdLayerUpperRelator x p : R) : G) =
      q ((thirdLayerUpperRelator x' p : R) : G)
    simp only [thirdLayerUpperRelator, ite_eq_left hp, map_pow]
    rw [he, ((hcomm p.val.1 _).symm).mul_pow, hsq, mul_one]
  · change q ((thirdLayerUpperRelator x p : R) : G) =
      q ((thirdLayerUpperRelator x' p : R) : G)
    simp only [thirdLayerUpperRelator, ite_eq_right hp, map_commutatorElement]
    rw [he, commutatorElement_mul_left_eq_conj_mul,
      commutatorElement_eq_one_iff_commute.mpr (hcomm _ _), mul_one, mul_inv_cancel]
    rw [he, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_commute.mpr (hcomm _ _).symm]
    simp [mul_assoc]

/-- The upper squares and commutators of a generating family span the
first relation layer modulo the next layer. -/
theorem thirdLayerUpperCoefficient_span_eq_top {d : ℕ} (x : Fin d → G)
    (hx : closure (Set.range x) = ⊤) :
    Submodule.span (ZMod 2) (Set.range (thirdLayerUpperCoefficient x)) = ⊤ := by
  let q := QuotientGroup.mk' K
  let qW := QuotientGroup.mk' ((K).subgroupOf R)
  let U := Submodule.span (ZMod 2) (Set.range (thirdLayerUpperCoefficient x))
  let M : Subgroup R := U.toAddSubgroup.toSubgroup.comap qW
  let L : Subgroup (G ⧸ K) := M.map (q.comp (R).subtype)
  have hL : L ≤ (R).map q := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, a.property, rfl⟩
  let _ : L.Normal := normal_of_le_center (hL.trans (exponentTwoLayer_quotient_central R))
  let f := QuotientGroup.mk' L
  let y := f ∘ q ∘ x
  have hfSurj : Function.Surjective (f.comp q) :=
    (show Function.Surjective f from QuotientGroup.mk'_surjective L).comp
      (show Function.Surjective q from QuotientGroup.mk'_surjective K)
  have hy : closure (Set.range y) = ⊤ := by
    change closure (Set.range ((f.comp q) ∘ x)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, hx,
      map_top_of_surjective _ hfSurj]
  have hrel (p : Idx d) : q (thirdLayerUpperRelator x p : G) ∈ L := by
    refine ⟨thirdLayerUpperRelator x p, ?_, rfl⟩
    change thirdLayerUpperCoefficient x p ∈ U
    exact Submodule.subset_span (Set.mem_range_self p)
  have hcomm : ∀ i j, Commute (y i) (y j) := by
    suffices h : ∀ i j, i < j → Commute (y i) (y j) by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact h i j hij
      · exact Commute.refl _
      · exact (h j i hji).symm
    intro i j hij
    apply commutatorElement_eq_one_iff_commute.mp
    change ⁅f (q (x i)), f (q (x j))⁆ = 1
    rw [← map_commutatorElement, ← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    simpa only [thirdLayerUpperRelator, ite_eq_right hij.ne] using hrel ⟨(i, j), hij.le⟩
  have hsq (i : Fin d) : y i ^ 2 = 1 := by
    change f (q (x i)) ^ 2 = 1
    rw [← map_pow, ← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    simpa [thirdLayerUpperRelator] using hrel ⟨(i, i), le_rfl⟩
  let _ : IsMulCommutative (closure (Set.range y)) := isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hcomm i j)
  have hall (a b : (G ⧸ K) ⧸ L) : Commute a b :=
    setLike_mul_comm (s := closure (Set.range y)) (hy.symm ▸ mem_top a) (hy.symm ▸ mem_top b)
  let sq : ((G ⧸ K) ⧸ L) →* ((G ⧸ K) ⧸ L) :=
    { toFun a := a ^ 2
      map_one' := one_pow 2
      map_mul' a b := (hall a b).mul_pow 2 }
  have hker : closure (Set.range y) ≤ sq.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hsq i
  have hsqAll (a : (G ⧸ K) ⧸ L) : a ^ 2 = 1 :=
    hker (hy.symm ▸ mem_top a)
  have hRq : (R).map q ≤ L := by
    have hf : R ≤ (f.comp q).ker :=
      exponentTwoLayer_top_le_ker (f.comp q) (fun a b => hall _ _) (fun a => hsqAll _)
    rintro _ ⟨a, ha, rfl⟩
    exact (QuotientGroup.eq_one_iff (q a)).mp (hf ha)
  apply top_unique
  intro u _
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective ((K).subgroupOf R) u.toMul
  have hau : Additive.ofMul (qW a) = u := congrArg Additive.ofMul ha
  rw [← hau]
  obtain ⟨b, hb, he⟩ := hRq ⟨a, a.property, rfl⟩
  change q (b : G) = q (a : G) at he
  have hq := (upperProjection_eq_iff b a).mp he
  change Additive.ofMul (qW b) ∈ U at hb
  rw [← hq]
  exact hb

/-- The first relation coefficients of lifts of any binary basis span the
first relation layer of a finite 2-group modulo the next layer. -/
theorem thirdLayerUpperCoefficient_span_eq_top_of_basis_lifts [Finite G] (hG : IsPGroup 2 G)
    {d : ℕ} (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (x : Fin d → G)
    (hx : ∀ i, v (Additive.ofMul
      (QuotientGroup.mk' ((R).subgroupOf (⊤ : Subgroup G)) ⟨x i, mem_top _⟩)) =
        Pi.single i 1) :
    Submodule.span (ZMod 2) (Set.range (thirdLayerUpperCoefficient x)) = ⊤ := by
  have hmap : ((R).subgroupOf (⊤ : Subgroup G)).map
      (Subgroup.topEquiv (G := G)).toMonoidHom = R :=
    map_subgroupOf_eq_of_le le_top
  let q := QuotientGroup.congr ((R).subgroupOf (⊤ : Subgroup G)) R
    (Subgroup.topEquiv (G := G)) hmap
  let e := q.symm.trans (AddEquiv.toMultiplicativeRight v.toAddEquiv)
  apply thirdLayerUpperCoefficient_span_eq_top x
  apply closure_eq_top_of_lifts_binary_basis hG e (Pi.basisFun (ZMod 2) (Fin d))
  intro i
  have hq : q.symm (QuotientGroup.mk' R (x i)) =
      QuotientGroup.mk' ((R).subgroupOf (⊤ : Subgroup G)) ⟨x i, mem_top _⟩ := by
    apply q.injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  change Multiplicative.ofAdd (v (Additive.ofMul (q.symm (QuotientGroup.mk' R (x i))))) =
    Multiplicative.ofAdd (Pi.basisFun (ZMod 2) (Fin d) i)
  rw [hq, hx, Pi.basisFun_apply]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirdLayerUpperCoefficient_eq_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirdLayerUpperCoefficient_eq_of_lifts

/-- info: 'Erdos1160.Higman.thirdLayerUpperCoefficient_span_eq_top_of_basis_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirdLayerUpperCoefficient_span_eq_top_of_basis_lifts
