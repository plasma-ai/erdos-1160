module

public import Erdos1160.HigmanRankOneHyperplane
public import Erdos1160.HigmanRankOneProjection
public import Erdos1160.HigmanThirdLayerRankOneCount
public import Erdos1160.ThirdLayerNormalizedCoordinates
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

private theorem map_bitWord_general {G H : Type*} [Group G] [Group H] (f : G →* H)
    {d : ℕ} (a : Fin d → G) (v : Fin d → ZMod 2) : f (bitWord a v) = bitWord (f ∘ a) v := by
  induction d with
  | zero => exact map_one f
  | succ d ih => rw [bitWord, bitWord, map_mul, map_pow, ih]; rfl

private theorem oneRank_eval {d k : ℕ} (hk : 1 ≤ k) (i : Fin (d + 1)) (w : Fin k → ZMod 2) :
    diagonalCommutatorPairing hk i w = (Pi.single i 1 : Fin (d + 1) → ZMod 2) 0 * w ⟨0, hk⟩ := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [diagonalCommutatorPairing]
  · simp [diagonalCommutatorPairing]

private theorem oneRank_form
    {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {d k : ℕ} (hk : 1 ≤ k) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (v : V ≃ₗ[ZMod 2] (Fin (d + 1) → ZMod 2)) (w : W ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (h : ∀ i a, c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a))
    (a : W) (b : V) : c a b = v b 0 * w a ⟨0, hk⟩ := by
  have he : (c a).comp v.symm.toLinearMap =
      (w a ⟨0, hk⟩) • (LinearMap.proj 0 : (Fin (d + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
    apply (Pi.basisFun (ZMod 2) (Fin (d + 1))).ext
    intro i
    rw [Pi.basisFun_apply]
    change c a (v.symm (Pi.single i 1)) = w a ⟨0, hk⟩ * (Pi.single i 1 : Fin (d + 1) → ZMod 2) 0
    rw [h, oneRank_eval, mul_comm]
  have he' := DFunLike.congr_fun he (v b)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_comm] using he'

set_option maxHeartbeats 800000 in
/-- A rank-one commutator pairing admits a chart whose hyperplane coefficients
lie in the prescribed two-bit fibers. -/
theorem exists_rankOneThirdLayerChart_of_coordinates
    {G : Type*} [Group G] {d k : ℕ} (hk : 1 ≤ k)
    (v : ExponentTwoLayerSpace (⊤ : Subgroup G) ≃ₗ[ZMod 2] (Fin (d + 1) → ZMod 2))
    (w : ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G)) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (x : G) : V := Additive.ofMul
      (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let qW (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 2)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ (a : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (qW a) (qV x)))) : G) = ⁅(a : G), x⁆) →
      (∀ i a, c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a)) →
      ∃ t : ℕ, 2 * t ≤ d ∧ ∃ C : ThirdLayerRelatorData (d + 1) k,
        RankOneThirdLayerRelators hk t C ∧ Nonempty (ThirdLayerChart C G) := by
  dsimp only
  intro e c hc hdiag
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let q := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qV (g : G) := Additive.ofMul (q ⟨g, mem_top g⟩)
  let q' := QuotientGroup.mk' (K.subgroupOf R)
  let qW (a : R) := Additive.ofMul (q' a)
  let φ := K.subtype.comp e.symm.toMonoidHom
  let π := v.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp
    (q.comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom)
  have hπ (g : G) : (π g).toAdd = v (qV g) := rfl
  have hπker : π.ker = R := by
    ext g
    change π g = 1 ↔ g ∈ R
    rw [← Multiplicative.toAdd.injective.eq_iff, hπ]
    change v (qV g) = 0 ↔ _
    rw [← map_zero v, v.injective.eq_iff]
    change (⟨g, mem_top g⟩ : (⊤ : Subgroup G)) ∈ q.ker ↔ _
    rw [show q.ker = R.subgroupOf ⊤ from QuotientGroup.ker_mk' _]
    rfl
  have hπsurj : Function.Surjective π := v.surjective.comp
    ((QuotientGroup.mk'_surjective _).comp (Subgroup.topEquiv (G := G)).symm.surjective)
  have hc' (a : R) (g : G) :
      φ (Multiplicative.ofAdd ((π g).toAdd 0 * w (qW a) ⟨0, hk⟩)) = ⁅(a : G), g⁆ := by
    rw [hπ, ← oneRank_form hk c v w hdiag]
    exact hc a g
  have hcent (g : G) (hg : (π g).toAdd 0 = 0) (a : R) : Commute g (a : G) := by
    have h := hc' a g
    rw [hg, zero_mul] at h
    exact (commutatorElement_eq_one_iff_commute.mp (h.symm.trans φ.map_one)).symm
  have hP3 : Nat.card K = 2 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
  have hKcent : K ≤ center G := normal_card_two_le_center K hP3
  have hKsq (a : G) (ha : a ∈ K) : a ^ 2 = 1 := by
    let b : K := ⟨a, ha⟩
    have hb : b ^ 2 = 1 := (congrArg (fun n : ℕ => b ^ n) hP3.symm).trans pow_card_eq_one'
    exact congrArg Subtype.val hb
  have hcomm (a b : R) : Commute (a : G) (b : G) :=
    commute_of_le_exponentTwoLayer hKcent hKsq le_sup_left le_rfl a b
  let : CommGroup R := { (inferInstance : Group R) with
    mul_comm := fun a b => Subtype.ext (hcomm a b).eq }
  obtain ⟨x, y, z, hx, hy, hz, hword, _, _⟩ := exists_thirdLayer_normalized_coordinates v w e
  let zR : R := Subgroup.inclusion (exponentTwoLayer_le R) z
  let Y (j : Fin k) : G := y j
  let s (j : Fin k) : ZMod 2 := (e ⟨(Y j) ^ 2, square_mem_exponentTwoLayer (y j).property⟩).toAdd
  have hpow (a : ZMod 2) : (z : G) ^ a.val = φ (Multiplicative.ofAdd a) := by
    rcases zmod_two_cases a with rfl | rfl
    · rw [ZMod.val_zero, pow_zero]
      exact φ.map_one.symm
    · have he : (z : G) = φ (Multiplicative.ofAdd 1) := by
        change (z : G) = (e.symm (Multiplicative.ofAdd 1) : G)
        rw [← hz, e.symm_apply_apply]
      rw [show (1 : ZMod 2).val = 1 by decide, pow_one, he]
  have hs (j : Fin k) : y j ^ 2 = zR ^ (s j).val := by
    apply Subtype.ext
    change (Y j) ^ 2 = (z : G) ^ (s j).val
    rw [hpow]
    change (Y j) ^ 2 = (e.symm (e ⟨(Y j) ^ 2, _⟩) : G)
    rw [e.symm_apply_apply]
  have hZsq : zR ^ 2 = 1 := Subtype.ext (hKsq z z.property)
  let M := abelianKernelMulEquiv s y zR hZsq (fun a => Commute.all _ a)
    (fun i j => Commute.all (y i) (y j)) hs hword
  let O := binaryOmega (Additive R)
  let Ω : Subgroup R := O.toSubgroup'
  let MO := binaryOmegaCongr M.toAdditive
  let τ : Ω →* Multiplicative (ZMod 2) :=
    ((abelianKernelLambda s).comp MO.symm.toAddMonoidHom).toMultiplicative
  obtain ⟨t, ht, b, u, hu, hτ⟩ := exists_rankOneHyperplane_lifts π hπsurj R hπker hcent Ω
    (fun _ => Iff.rfl) τ
  let a : Fin (d + 1) → G := Fin.cons (x 0) u
  have hx0 : (π (x 0)).toAdd = Pi.single 0 1 := (hπ _).trans (hx 0)
  have hhead : (π (x 0)).toAdd 0 = 1 := by rw [hx0, Pi.single_eq_same]
  have htail (j : Fin d) : (π (u j)).toAdd 0 = 0 := by rw [hu, Fin.cons_zero]
  have hact (i : Fin (d + 1)) (b : R) :
      φ (Multiplicative.ofAdd (diagonalCommutatorPairing hk i (w (qW b)))) = ⁅(b : G), a i⁆ := by
    rw [oneRank_eval, ← hc']
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show a 0 = x 0 from Fin.cons_zero _ _, hhead]; simp
    · rw [show a j.succ = u j from Fin.cons_succ _ _ _, htail]; simp
  let recoord : Multiplicative (Fin (d + 1) → ZMod 2) →*
      Multiplicative (Fin (d + 1) → ZMod 2) :=
    { toFun := fun f => Multiplicative.ofAdd (Fin.cons (f.toAdd 0) (b.equivFun (Fin.tail f.toAdd)))
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp [toAdd_one, show Fin.tail (0 : Fin (d + 1) → ZMod 2) = 0 from rfl]
      map_mul' := by
        intro f g
        apply Multiplicative.toAdd.injective
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · change b.equivFun (Fin.tail (f.toAdd + g.toAdd)) j =
            b.equivFun (Fin.tail f.toAdd) j + b.equivFun (Fin.tail g.toAdd) j
          have he : Fin.tail (f.toAdd + g.toAdd) = Fin.tail f.toAdd + Fin.tail g.toAdd := rfl
          rw [he, map_add, Pi.add_apply] }
  have hrinj : Function.Injective recoord := by
    intro f g hh
    apply Multiplicative.toAdd.injective
    have he := congrArg Multiplicative.toAdd hh
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [recoord] using congrFun he 0
    · have hh' := congrArg Fin.tail he
      have ht' : b.equivFun (Fin.tail f.toAdd) = b.equivFun (Fin.tail g.toAdd) := by
        simpa [recoord] using hh'
      exact congrFun (b.equivFun.injective ht') j
  let π' := recoord.comp π
  have hπa (i : Fin (d + 1)) : π' (a i) = Multiplicative.ofAdd (Pi.single i 1) := by
    apply Multiplicative.toAdd.injective
    refine Fin.cases ?_ (fun j => ?_) i
    · change @Fin.cons d (fun _ => ZMod 2) ((π (x 0)).toAdd 0)
        (b.equivFun (Fin.tail (π (x 0)).toAdd)) = Pi.single 0 1
      rw [hx0]
      ext l
      refine Fin.cases ?_ (fun m => ?_) l
      · simp
      · have hz' : Fin.tail (Pi.single 0 1 : Fin (d + 1) → ZMod 2) = 0 := by
          ext j
          simp [Fin.tail]
        rw [hz']
        simp
    · change @Fin.cons d (fun _ => ZMod 2) ((π (u j)).toAdd 0)
        (b.equivFun (Fin.tail (π (u j)).toAdd)) = Pi.single j.succ 1
      rw [hu, Fin.cons_zero, Fin.tail_cons]
      ext l
      refine Fin.cases ?_ (fun m => ?_) l
      · simp
      · rw [Fin.cons_succ, Module.Basis.equivFun_self, Pi.single_apply]
        have hm : m.succ = j.succ ↔ j = m := Fin.succ_inj.trans eq_comm
        simp only [hm]
  have hgen : closure (Set.range (thirdLayerGenerators (z : G) Y a)) = ⊤ := by
    apply thirdLayerGenerators_eq_top_of_quotient π' _ _ _ hπa
    intro g hg
    have hpg : π g = 1 := hrinj ((show recoord (π g) = 1 from hg).trans recoord.map_one.symm)
    have hgR : g ∈ R := hπker ▸ hpg
    obtain ⟨p, hp⟩ := hword.surjective ⟨g, hgR⟩
    refine ⟨p, ?_⟩
    have hh := congrArg (fun r : R => (r : G)) hp
    change R.subtype (_ * _) = g at hh
    rw [map_mul, map_bitWord_general, map_pow] at hh
    exact hh
  let code (g : R) : ThirdLayerCoordinate k := abelianKernelEquivProd s (M.symm g)
  have hcode (g : R) : bitWord y (code g).1 * zR ^ (code g).2.val = g := M.apply_symm_apply g
  have hcodeG (g : R) : thirdLayerWord (z : G) Y (code g) = g := by
    have h := congrArg (fun a : R => (a : G)) (hcode g)
    change R.subtype (_ * _) = _ at h
    rw [map_mul, map_bitWord_general, map_pow] at h
    exact h
  let comm (g h : G) : R := ⟨⁅g, h⁆, ambient_commutator_mem_second g h⟩
  let sq (g : G) : R := ⟨g ^ 2, square_mem_exponentTwoLayer (mem_top g)⟩
  let C : ThirdLayerRelatorData (d + 1) k :=
    { coeff := fun p => if p.val.1 = p.val.2 then code (sq (a p.val.1))
        else code (comm (a p.val.1) (a p.val.2))
      lowerSquare := s
      action := fun i j => diagonalCommutatorPairing hk i (Pi.single j 1) }
  have hCw (p : Idx (d + 1)) (hp : p.val.1 < p.val.2) :
      bitWord y (C.coeff p).1 * zR ^ (C.coeff p).2.val = comm (a p.val.1) (a p.val.2) := by
    simpa only [C, ite_eq_right hp.ne] using hcode (comm (a p.val.1) (a p.val.2))
  let hC : ThirdLayerChart C G :=
    { z := z
      y := Y
      x := a
      central_z := hKcent z.property
      z_square := hKsq _ z.property
      lower_comm := fun i j => hcomm (y i) (y j)
      lower_square := fun j => congrArg (fun b : R => (b : G)) (hs j)
      action_eq := by
        intro i j
        change ⁅a i, (y j : G)⁆ = (z : G) ^ (diagonalCommutatorPairing hk i (Pi.single j 1)).val
        rw [hpow, ← hy j, hact]
        have hmem : ⁅(y j : G), a i⁆ ∈ K :=
          mem_sup_left (commutator_mem_commutator (y j).property (mem_top (a i)))
        have h := hKsq _ hmem
        have hi := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h)
        exact (commutatorElement_inv (y j : G) (a i)).symm.trans hi
      upper_square := by
        intro i
        change a i ^ 2 = thirdLayerWord (z : G) Y (if i = i then code (sq (a i)) else _)
        rw [ite_eq_left rfl, hcodeG]
      upper_comm := by
        intro p hp
        change ⁅a p.val.1, a p.val.2⁆ =
          thirdLayerWord (z : G) Y (if p.val.1 = p.val.2 then _ else code (comm (a p.val.1) (a p.val.2)))
        rw [ite_eq_right hp.ne, hcodeG]
      generators := hgen }
  refine ⟨t, ht, C, ⟨rfl, ?_⟩, ⟨hC⟩⟩
  intro p
  change ∃ q : binaryOmega (Additive (AbelianKernel s)),
    q.val = rankOneThirdLayerCoordinateEquiv s (C.coeff p.val) ∧
    rankOneThirdLayerSigma hk s q.val = 0 ∧ abelianKernelLambda s q = rankOneThirdLayerValue t p
  let i : Fin d := ⟨p.val.val.1.val - 1, by
    have h := p.val.val.1.isLt
    have hi := p.property.2
    omega⟩
  let j : Fin d := ⟨p.val.val.2.val - 1, by
    have h := p.val.val.2.isLt
    have hi := p.property.2
    have hj : p.val.val.1.val < p.val.val.2.val := p.property.1
    omega⟩
  have hi : i.succ = p.val.val.1 := Fin.ext (by have h := p.property.2; dsimp [i]; omega)
  have hj : j.succ = p.val.val.2 := Fin.ext (by
    have h : p.val.val.1.val < p.val.val.2.val := p.property.1
    dsimp [j]; omega)
  obtain ⟨r, hr, hrτ⟩ := hτ i j
  let m := MO.symm (show O from r)
  have hmr : (M m.val.toMul : R) = (r : R) := congrArg Subtype.val (MO.apply_symm_apply (show O from r))
  have hcomm' : ((r : R) : G) = ⁅a p.val.val.1, a p.val.val.2⁆ := by
    rw [← hi, ← hj]
    exact hr
  have hcword : M (rankOneThirdLayerCoordinateEquiv s (C.coeff p.val)).toMul = (r : R) := by
    apply Subtype.ext
    have hw := congrArg (fun a : R => (a : G)) (hCw p.val p.property.1)
    exact hw.trans hcomm'.symm
  refine ⟨m, ?_, ?_, hrτ⟩
  · exact Additive.toMul.injective (M.injective (hmr.trans hcword.symm))
  · have hzero := rankOne_commutator_projection_eq_zero hP3 (x 0) (u i) (u j)
      (hcent _ (htail i)) (hcent _ (htail j)) (fun s => φ (Multiplicative.ofAdd s))
      (Subtype.val_injective.comp (e.symm.injective.comp Multiplicative.ofAdd.injective)) φ.map_one
      (fun a => w (qW a) ⟨0, hk⟩) (by
        intro a
        simpa only [hhead, one_mul] using hc' a (x 0))
    have hq : w (qW (r : R)) ⟨0, hk⟩ = 0 := by
      have he : (r : R) = ⟨⁅u i, u j⁆, ambient_commutator_mem_second _ _⟩ := Subtype.ext hr
      rwa [he]
    let ρ := w.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp q'
    have hρy (j : Fin k) : ρ (y j) = Multiplicative.ofAdd (Pi.single j 1) :=
      congrArg Multiplicative.ofAdd (hy j)
    have hρz : ρ zR = 1 := by
      have hk' : zR ∈ q'.ker := by
        rw [show q'.ker = K.subgroupOf R from QuotientGroup.ker_mk' _]
        exact z.property
      change w.toLinearMap.toAddMonoidHom.toMultiplicativeRight (q' zR) = 1
      rw [show q' zR = 1 from hk', map_one]
    have hproj := map_abelianKernelMulEquiv s y zR hZsq (fun a => Commute.all _ a)
      (fun i j => Commute.all (y i) (y j)) hs hword ρ hρy hρz m.val.toMul
    rw [show M m.val.toMul = (r : R) from hmr] at hproj
    have hproj' := congrFun (congrArg Multiplicative.toAdd hproj) ⟨0, hk⟩
    exact hproj'.symm.trans hq

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_rankOneThirdLayerChart_of_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_rankOneThirdLayerChart_of_coordinates
