module

public import Erdos1160.HigmanCentralThirdLayerSixteenExterior
public import Erdos1160.HigmanCentralThirdLayerSixteenIntrinsic

import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanBinaryRankOnePencil
import Erdos1160.SecondLayerSquareMap
import Erdos1160.ThirdLayerRankTwoExteriorExistence
import all Erdos1160.TwoGroupSmallThirdLayer

/-!
# The exterior rank-two chart for a spanning central third layer of order sixteen
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- A central elementary third layer of order sixteen with all scalar
rank bounds at most two, one of rank two, and spanning mixed pairing. -/
def HasCentralThirdLayerSixteenRankTwoSpanning (G : FiniteGrp.{0}) : Prop :=
  exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G)
      (l : (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂),
      RepresentsSixteenLayerPairing e c ∧ Module.finrank 𝔽₂ (c.compr₂ l).flip.range = 2 ∧
      (∀ a : (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ a).flip.range ≤ 2) ∧
      Submodule.span 𝔽₂ (Set.range fun p :
        ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ×
          ExponentTwoLayerSpace (⊤ : Subgroup G) => c p.1 p.2) = ⊤

private theorem rankTwoSpanning_first_coordinate {G : FiniteGrp.{0}}
    (h : HasCentralThirdLayerSixteenRankTwoSpanning G) :
    exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G ∧
    ∃ (e : SixteenCentralCoordinates G) (c : SixteenLayerPairing G),
      RepresentsSixteenLayerPairing e c ∧
      Module.finrank 𝔽₂ (c.compr₂ (LinearMap.proj 0)).flip.range = 2 ∧
      (∀ l : (Fin 4 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.compr₂ l).flip.range ≤ 2) ∧
      Submodule.span 𝔽₂ (Set.range fun p :
        ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ×
          ExponentTwoLayerSpace (⊤ : Subgroup G) => c p.1 p.2) = ⊤ := by
  obtain ⟨hcent, e, c, l, hc, hr, hcap, hspan⟩ := h
  let B := Fin 4 → 𝔽₂
  have hln : l ≠ 0 := by
    rintro rfl
    have hz : (c.compr₂ (0 : B →ₗ[𝔽₂] 𝔽₂)).flip = 0 := by
      ext x y
      rfl
    rw [hz, LinearMap.range_zero, finrank_bot] at hr
    contradiction
  let A : B →ₗ[𝔽₂] (Fin 1 → 𝔽₂) := LinearMap.pi (fun _ => l)
  have hA : Function.Surjective A := by
    intro f
    obtain ⟨x, hx⟩ := exists_binary_evaluation_one l hln
    refine ⟨f 0 • x, ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    change l (f 0 • x) = f j
    simp [hj, hx]
  have hd : Module.finrank 𝔽₂ B = 4 := by simp [B]
  obtain ⟨h₁, u, hu⟩ := exists_binary_coordinate_equiv_of_surjective hd A hA
  let e' := e.trans u.toAddEquiv.toMultiplicative
  let c' := c.compr₂ u.toLinearMap
  refine ⟨hcent, e', c', ?_, ?_, ?_, ?_⟩
  · intro y x
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let v (g : G) := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
    let w (a : R) := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    change ((e.symm (Multiplicative.ofAdd (u.symm (u (c (w y) (v x)))))) : G) = ⁅(y : G), x⁆
    rw [LinearEquiv.symm_apply_apply]
    exact hc y x
  · have he : c'.compr₂ (LinearMap.proj 0) = c.compr₂ l := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact (hu (c x y) 0).symm
    rwa [he]
  · intro a
    have he : c'.compr₂ a = c.compr₂ (a.comp u.toLinearMap) := rfl
    rw [he]
    exact hcap _
  · change Submodule.span 𝔽₂ (Set.range (u ∘ fun p :
        ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ×
          ExponentTwoLayerSpace (⊤ : Subgroup G) => c p.1 p.2)) = ⊤
    rw [Set.range_comp]
    change Submodule.span 𝔽₂ (u.toLinearMap '' Set.range _) = ⊤
    rw [← Submodule.map_span, hspan, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr u.surjective

private def activeLowerCoordinate {d : ℕ} (hd : 2 ≤ d) (i : Fin 2) : Fin d := Fin.castLE hd i

private def firstTwoCoordinates {d : ℕ} (hd : 2 ≤ d) : (Fin d → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ × 𝔽₂ :=
  (LinearMap.proj (activeLowerCoordinate hd 0)).prod (LinearMap.proj (activeLowerCoordinate hd 1))

private def splitFirstTwoCoordinates {d : ℕ} (hd : 2 ≤ d) :
    (Fin d → 𝔽₂) ≃ₗ[𝔽₂] (𝔽₂ × 𝔽₂) × (Fin (d - 2) → 𝔽₂) :=
  let j : Fin 2 ⊕ Fin (d - 2) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  (LinearEquiv.funCongrLeft 𝔽₂ 𝔽₂ j).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin (d - 2)) 𝔽₂ 𝔽₂).trans
      ((LinearEquiv.finTwoArrow 𝔽₂ 𝔽₂).prodCongr (LinearEquiv.refl 𝔽₂ _)))

private theorem splitFirstTwoCoordinates_first {d : ℕ} (hd : 2 ≤ d) (x : Fin d → 𝔽₂) :
    (splitFirstTwoCoordinates hd x).1 = firstTwoCoordinates hd x := by
  rfl

private theorem firstTwoCoordinates_surjective {d : ℕ} (hd : 2 ≤ d) :
    Function.Surjective (firstTwoCoordinates hd) := by
  intro a
  obtain ⟨v, hv⟩ := (splitFirstTwoCoordinates hd).surjective (a, 0)
  exact ⟨v, (splitFirstTwoCoordinates_first hd v).symm.trans (congrArg Prod.fst hv)⟩

private theorem diagonal_dot_of_two {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (C : (Fin d → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂) →ₗ[𝔽₂] (Fin 4 → 𝔽₂))
    (hC : ∀ i w, C (Pi.single i 1) w 0 = diagonalCommutatorPairing hk i w)
    (x : Fin d → 𝔽₂) (y : Fin k → 𝔽₂) :
    C x y 0 =
      (firstTwoCoordinates hd x).1 * (firstTwoCoordinates hk y).1 +
      (firstTwoCoordinates hd x).2 * (firstTwoCoordinates hk y).2 := by
  let L := (LinearMap.proj 0).comp (C.flip y)
  let M : (Fin d → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ :=
    y (activeLowerCoordinate hk 0) • LinearMap.proj (activeLowerCoordinate hd 0) +
      y (activeLowerCoordinate hk 1) • LinearMap.proj (activeLowerCoordinate hd 1)
  have he : L = M := by
    apply (Pi.basisFun 𝔽₂ (Fin d)).ext
    intro i
    rw [Pi.basisFun_apply]
    change C (Pi.single i 1) y 0 =
      y (activeLowerCoordinate hk 0) * (Pi.single i 1 : Fin d → 𝔽₂) (activeLowerCoordinate hd 0) +
      y (activeLowerCoordinate hk 1) * (Pi.single i 1 : Fin d → 𝔽₂) (activeLowerCoordinate hd 1)
    rw [hC]
    by_cases hi : i.val < 2
    · rcases (show i.val = 0 ∨ i.val = 1 by omega) with h₀ | h₁
      · have hi₀ : i = activeLowerCoordinate hd 0 := Fin.ext h₀
        subst i
        simp [diagonalCommutatorPairing, activeLowerCoordinate, Fin.ext_iff]
        rfl
      · have hi₁ : i = activeLowerCoordinate hd 1 := Fin.ext h₁
        subst i
        simp [diagonalCommutatorPairing, activeLowerCoordinate, Fin.ext_iff]
        rfl
    · have h₀ : activeLowerCoordinate hd 0 ≠ i := fun h => hi (by rw [← h]; change 0 < 2; decide)
      have h₁ : activeLowerCoordinate hd 1 ≠ i := fun h => hi (by rw [← h]; change 1 < 2; decide)
      simp [diagonalCommutatorPairing, hi, Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₁]
  change C x y 0 = x (activeLowerCoordinate hd 0) * y (activeLowerCoordinate hk 0) +
    x (activeLowerCoordinate hd 1) * y (activeLowerCoordinate hk 1)
  simpa only [L, M, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.flip_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_comm] using LinearMap.congr_fun he x

private theorem exterior_basis_coefficient {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (C : (Fin d → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂) →ₗ[𝔽₂] (Fin 4 → 𝔽₂))
    (hC : ∀ i w, C (Pi.single i 1) w 0 = diagonalCommutatorPairing hk i w)
    (hex : ∃ x w, firstTwoCoordinates hk w = 0 ∧ C x w ≠ 0) :
    ∃ (l : Fin 3) (i : Fin d) (j : Fin k), 2 ≤ j.val ∧
      C (Pi.single i 1) (Pi.single j 1) l.succ = 1 := by
  by_contra! h
  obtain ⟨x, w, hw, hn⟩ := hex
  have hz (j : Fin k) (hj : 2 ≤ j.val) : C x (Pi.single j 1) = 0 := by
    funext l
    refine Fin.cases ?_ (fun a => ?_) l
    · have hfirst : firstTwoCoordinates hk (Pi.single j 1) = 0 := by
        have h₀ : activeLowerCoordinate hk 0 ≠ j := fun e => by
          have he := congrArg Fin.val e
          change 0 = j.val at he
          omega
        have h₁ : activeLowerCoordinate hk 1 ≠ j := fun e => by
          have he := congrArg Fin.val e
          change 1 = j.val at he
          omega
        simp [firstTwoCoordinates, Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₁]
      change C x (Pi.single j 1) 0 = 0
      rw [diagonal_dot_of_two hd hk C hC, hfirst]
      simp
    · let L := (LinearMap.proj a.succ).comp (C.flip (Pi.single j 1))
      have hL : L = 0 := by
        apply (Pi.basisFun 𝔽₂ (Fin d)).ext
        intro i
        rw [Pi.basisFun_apply]
        change C (Pi.single i 1) (Pi.single j 1) a.succ = 0
        exact (show ∀ b : 𝔽₂, b ≠ 1 → b = 0 by decide) _ (h a i j hj)
      exact LinearMap.congr_fun hL x
  apply hn
  have hsum : (∑ j : Fin k, w j • Pi.single j 1) = w := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [← hsum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases hj : 2 ≤ j.val
  · rw [hz j hj, smul_zero]
  · rcases (show j.val = 0 ∨ j.val = 1 by omega) with h₀ | h₁
    · have he : j = activeLowerCoordinate hk 0 := Fin.ext h₀
      have hw₀ : w j = 0 := he ▸ congrArg Prod.fst hw
      rw [hw₀, zero_smul]
    · have he : j = activeLowerCoordinate hk 1 := Fin.ext h₁
      have hw₁ : w j = 0 := he ▸ congrArg Prod.snd hw
      rw [hw₁, zero_smul]

private theorem rankTwoCoordinate_exterior {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (C : (Fin d → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂) →ₗ[𝔽₂] (Fin 4 → 𝔽₂))
    (hC : ∀ i w, C (Pi.single i 1) w 0 = diagonalCommutatorPairing hk i w)
    (hspan : Submodule.span 𝔽₂ (Set.range (fun p : (Fin d → 𝔽₂) × (Fin k → 𝔽₂) => C p.1 p.2)) = ⊤)
    (q : (Fin d → 𝔽₂) → (Fin k → 𝔽₂))
    (β : (Fin d → 𝔽₂) →ₗ[𝔽₂] (Fin d → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂))
    (hquad : ∀ x y, q (x + y) = q x + q y + β x y)
    (hqspan : Submodule.span 𝔽₂ (Set.range q) = ⊤) (hdiag : ∀ x, C x (q x) = 0) :
    ∃ (l : Fin 3) (i : Fin d) (j : Fin k), 2 ≤ j.val ∧ C (Pi.single i 1) (Pi.single j 1) l.succ = 1 := by
  let V := (𝔽₂ × 𝔽₂) × (Fin (d - 2) → 𝔽₂)
  let E := splitFirstTwoCoordinates hd
  let q' : V → Fin k → 𝔽₂ := q ∘ E.symm
  let β' := β.compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  let C' := C.comp E.symm.toLinearMap
  have hq' (x y : V) : q' (x + y) = q' x + q' y + β' x y := by
    simpa only [q', β', Function.comp_apply, map_add, LinearMap.compl₁₂_apply,
      LinearEquiv.coe_coe] using hquad (E.symm x) (E.symm y)
  have hqspan' : Submodule.span 𝔽₂ (Set.range q') = ⊤ := by
    have h : Set.range q' = Set.range q := by
      rw [show q' = q ∘ E.symm from rfl, Set.range_comp, E.symm.surjective.range_eq, Set.image_univ]
    rwa [h]
  have hspan' : Submodule.span 𝔽₂ (Set.range fun p : V × (Fin k → 𝔽₂) => C' p.1 p.2) = ⊤ := by
    have h : Set.range (fun p : V × (Fin k → 𝔽₂) => C' p.1 p.2) =
        Set.range (fun p : (Fin d → 𝔽₂) × (Fin k → 𝔽₂) => C p.1 p.2) := by
      ext y
      constructor
      · rintro ⟨⟨x, w⟩, rfl⟩
        exact ⟨(E.symm x, w), rfl⟩
      · rintro ⟨⟨x, w⟩, rfl⟩
        refine ⟨(E x, w), ?_⟩
        change C (E.symm (E x)) w = C x w
        rw [E.symm_apply_apply]
    rwa [h]
  have hfirst (x : V) : x.1.1 * (firstTwoCoordinates hk (q' x)).1 +
      x.1.2 * (firstTwoCoordinates hk (q' x)).2 = 0 := by
    have h : firstTwoCoordinates hd (E.symm x) = x.1 := by
      rw [← splitFirstTwoCoordinates_first hd]
      exact congrArg Prod.fst (E.apply_symm_apply x)
    rw [← h, ← diagonal_dot_of_two hd hk C hC]
    exact congrFun (hdiag (E.symm x)) 0
  obtain ⟨x, w, hw, hne⟩ := exists_nonzero_pairing_on_visible_kernel
    (firstTwoCoordinates hk) (firstTwoCoordinates_surjective hk) q' β' hq' hqspan'
    C' hspan' (fun x => hdiag (E.symm x)) hfirst
  exact exterior_basis_coefficient hd hk C hC ⟨E.symm x, w, hw, hne⟩

/-- The spanning rank-two family of actual groups admits the exterior chart
with every scalar Jacobi equation retained. -/
theorem sixteenRankTwoSpanning_exterior_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerSixteenRankTwoSpanning G) :
    ∃ d k : ℕ, d + k + 4 = n ∧ d = Group.rank G ∧ 2 ≤ d ∧
      ∃ hk : 2 ≤ k, HasSixteenRankTwoExteriorChart d hk G := by
  obtain ⟨hcent, e, c, hc, hrank, hcap, hmixed⟩ := rankTwoSpanning_first_coordinate h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let d := Group.rank G
  let k := n - d - 4
  have hK : Nat.card K = 2 ^ 4 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin 4 → 𝔽₂) = 2 ^ 4
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hdn : d + 4 ≤ n := rank_add_thirdLayerExponent_le hG hK
  have horder : (4 + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ ((4 + k) + d) := hG.trans (congrArg (2 ^ ·) horder.symm)
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : Module.Finite 𝔽₂ V := Module.Finite.of_finite
  let : Module.Finite 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hr, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hr₂ : r = 2 := hr.trans hrank
  clear hr
  subst r
  let v := bV.equivFun
  let QV (g : G) : V :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨g, mem_top g⟩)
  let QW (r : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) r)
  obtain ⟨q, β, hq, _, _, hquad, hspan⟩ := exists_secondLayer_square_polarization G
  have hqdiag (x : V) : c (q x) x = 0 := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) x.toMul
    have hx : QV g = x := by
      change Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) g) = x
      rw [hg, ofMul_toMul]
    have hinj : Function.Injective (fun a : Fin 4 → 𝔽₂ => ((e.symm (Multiplicative.ofAdd a)) : G)) :=
      Subtype.val_injective.comp (e.symm.injective.comp Multiplicative.ofAdd.injective)
    apply hinj
    rw [← hx]
    let s : R := ⟨(g : G) ^ 2, square_mem_exponentTwoLayer (mem_top (g : G))⟩
    have he : q (QV g) = QW s := hq g
    rw [he]
    have hc' : ((e.symm (Multiplicative.ofAdd (c (QW s) (QV g)))) : G) = ⁅(s : G), (g : G)⁆ := hc s g
    change ((e.symm (Multiplicative.ofAdd (c (QW s) (QV g)))) : G) = ((e.symm 1) : G)
    rw [hc']
    change ⁅(g : G) ^ 2, (g : G)⁆ = ((e.symm 1) : G)
    rw [map_one]
    exact ((Commute.refl (g : G)).pow_left 2).commutator_eq
  let P := c.flip.compl₁₂ v.symm.toLinearMap w.symm.toLinearMap
  let q' : (Fin d → 𝔽₂) → Fin k → 𝔽₂ := w ∘ q ∘ v.symm
  let β' := (β.compl₁₂ v.symm.toLinearMap v.symm.toLinearMap).compr₂ w.toLinearMap
  have hP (i : Fin d) (y : Fin k → 𝔽₂) :
      P (Pi.single i 1) y 0 = diagonalCommutatorPairing hrk i y := by
    have hi : v.symm (Pi.single i 1) = bV i := by
      apply v.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, v, Module.Basis.equivFun_self, eq_comm]
    change c (w.symm y) (v.symm (Pi.single i 1)) 0 = _
    rw [hi, show c (w.symm y) (bV i) 0 = diagonalCommutatorPairing hrk i (w (w.symm y)) from hb i _,
      LinearEquiv.apply_symm_apply]
  have hPspan : Submodule.span 𝔽₂ (Set.range fun p : (Fin d → 𝔽₂) × (Fin k → 𝔽₂) => P p.1 p.2) = ⊤ := by
    have he : Set.range (fun p : (Fin d → 𝔽₂) × (Fin k → 𝔽₂) => P p.1 p.2) =
        Set.range (fun p : W × V => c p.1 p.2) := by
      ext z
      constructor
      · rintro ⟨⟨x, y⟩, rfl⟩
        exact ⟨(w.symm y, v.symm x), rfl⟩
      · rintro ⟨⟨y, x⟩, rfl⟩
        refine ⟨(v x, w y), ?_⟩
        change c (w.symm (w y)) (v.symm (v x)) = c y x
        rw [w.symm_apply_apply, v.symm_apply_apply]
    rwa [he]
  have hq' (x y : Fin d → 𝔽₂) : q' (x + y) = q' x + q' y + β' x y := by
    change w (q (v.symm (x + y))) =
      w (q (v.symm x)) + w (q (v.symm y)) + w (β (v.symm x) (v.symm y))
    rw [map_add, hquad, map_add, map_add]
  have hspan' : Submodule.span 𝔽₂ (Set.range q') = ⊤ := by
    change Submodule.span 𝔽₂ (Set.range (w.toLinearMap ∘ (q ∘ v.symm))) = ⊤
    rw [Set.range_comp, Set.range_comp, v.symm.surjective.range_eq, Set.image_univ,
      ← Submodule.map_span, hspan, Submodule.map_top, LinearMap.range_eq_top.mpr w.surjective]
  have hdiag (x : Fin d → 𝔽₂) : P x (q' x) = 0 := by
    change c (w.symm (w (q (v.symm x)))) (v.symm x) = 0
    rw [w.symm_apply_apply, hqdiag]
  obtain ⟨l, i, j, hj, hex⟩ := rankTwoCoordinate_exterior hrd hrk P hP hPspan q' β' hq' hspan' hdiag
  obtain ⟨C, hA, hJac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  have hAct (i : Fin d) (j : Fin k) : C.action i j = P (Pi.single i 1) (Pi.single j 1) := hA i j
  have hAct₀ (i : Fin d) (j : Fin k) :
      C.action i j 0 = diagonalCommutatorPairing hrk i (Pi.single j 1) :=
    (congrFun (hAct i j) 0).trans (hP i _)
  have hLow (s : Fin 3) : HasBinaryArrayRankAtMostTwo (fun a b => C.action a b s.succ) := by
    have he : (fun a b => C.action a b s.succ) =
        fun a b => (c.compr₂ (LinearMap.proj s.succ)).flip (v.symm (Pi.single a 1)) (w.symm (Pi.single b 1)) :=
      funext fun a => funext fun b => congrFun (hA a b) s.succ
    rw [he]
    exact hasBinaryArrayRankAtMostTwo_of_pairing _ (hcap (LinearMap.proj s.succ)) _ _
  have hL (s : Fin 4) (a : Fin d) :
      scalarArrayPairing (fun a b => C.action a b s) a =
        (LinearMap.proj s).comp (P (Pi.single a 1)) := by
    apply (Pi.basisFun 𝔽₂ (Fin k)).ext
    intro b
    rw [Pi.basisFun_apply, scalarArrayPairing_apply_single]
    exact congrFun (hAct a b) s
  have hOther (s : Fin 4) :
      jacobiCoefficientMap (scalarArrayPairing (fun a b => C.action a b s)) (fun p => (C.coeff p).1) = 0 := by
    have hf (a : Fin d) (x : Fin k → 𝔽₂) :
        scalarArrayPairing (fun a b => C.action a b s) a x = P (Pi.single a 1) x s :=
      LinearMap.congr_fun (hL s a) x
    funext t
    change scalarArrayPairing (fun a b => C.action a b s) t.val.1
        (C.coeff ⟨(t.val.2.1, t.val.2.2), t.property.2.le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) t.val.2.1
        (C.coeff ⟨(t.val.1, t.val.2.2), (t.property.1.trans t.property.2).le⟩).1 +
      scalarArrayPairing (fun a b => C.action a b s) t.val.2.2
        (C.coeff ⟨(t.val.1, t.val.2.1), t.property.1.le⟩).1 = 0
    simpa only [hf, P, LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearEquiv.coe_coe,
      Pi.add_apply, Pi.zero_apply] using congrFun (hJac t) s
  have hfirst :
      scalarArrayPairing (fun a b => C.action a b 0) = diagonalCommutatorPairing hrk := by
    funext a
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun (hL 0 a) x).trans (hP a x)
  have hDiagJac : jacobiCoefficientMap (diagonalCommutatorPairing hrk) (fun p => (C.coeff p).1) = 0 := by
    rw [← hfirst]
    exact hOther 0
  have hExterior : C.action i j l.succ = 1 := (congrFun (hAct i j) l.succ).trans hex
  exact ⟨d, k, by omega, rfl, hrd, hrk, C,
    ⟨hAct₀, hDiagJac, ⟨hLow, ⟨l, i, j, hj, hExterior⟩⟩, fun s => hOther s.succ⟩, hChart⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenRankTwoSpanning_exterior_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoSpanning_exterior_chart_cover
