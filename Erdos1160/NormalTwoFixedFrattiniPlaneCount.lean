module

public import Erdos1160.TernaryDisplacementPlane
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.TernaryDisplacementFixedIndex
public import Erdos1160.DihedralDisplacementGluing

import all Erdos1160.TernaryDisplacementFrattini
import Erdos1160.TernaryDisplacementPlaneCount
import all Erdos1160.PrimeActionConjugacy
import Erdos1160.EightAutomorphismOrder
import Erdos1160.OrderSixteenPrimeActions

/-!
# Counting normal Sylow two groups with one moving plane

The binary kernel is a central product of its displacement subgroup and
the fixed subgroup. The complement acts only on the displacement subgroup.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- A split group with a binary kernel in which the ternary generator
fixes the Frattini subgroup pointwise and moves one plane. -/
def HasNormalTwoFixedFrattiniPlane (a : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ P : FiniteGrp.{0}, Nat.card P = 2 ^ a ∧
    ∃ ψ : Multiplicative (ZMod 3) →* MulAut P,
      Nonempty (G ≃* P ⋊[ψ] Multiplicative (ZMod 3)) ∧
      let α := ψ (Multiplicative.ofAdd 1)
      (∀ x ∈ frattini P, α x = x) ∧ Group.rank (displacementSubgroup α) = 2

private theorem card_fixed_of_displacement_rank_two {P : Type} [Group P] [Finite P] {a : ℕ}
    (hP : Nat.card P = 2 ^ a) (α : MulAut P) (hα : α ^ 3 = 1)
    (hfix : ∀ x ∈ frattini P, α x = x) (hr : Group.rank (displacementSubgroup α) = 2) :
    Nat.card (α.toMonoidHom.eqLocus (MonoidHom.id P)) = 2 ^ (a - 2) := by
  let F := α.toMonoidHom.eqLocus (MonoidHom.id P)
  have htimes := card_fixed_mul_two_pow_displacement_rank (IsPGroup.of_card hP) α hα hfix
  rw [hr, hP] at htimes
  change Nat.card F * 2 ^ 2 = 2 ^ a at htimes
  have ha : 2 ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (by
    rw [← htimes]
    exact Nat.le_mul_of_pos_left _ Nat.card_pos)
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 2)
  rw [htimes, ← pow_add, Nat.sub_add_cancel ha]

/-- A split ternary extension whose induced rotation has a two-dimensional
moving space belongs to the counted family. -/
theorem hasNormalTwoFixedFrattiniPlane_of_moving_finrank {P G : FiniteGrp.{0}}
    {a : ℕ} (hP : Nat.card P = 2 ^ a)
    (ψ : Multiplicative (ZMod 3) →* MulAut P)
    (w : G ≃* P ⋊[ψ] Multiplicative (ZMod 3))
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (e : P ⧸ frattini P ≃* Multiplicative V)
    (hfix : ∀ x ∈ frattini P, ψ (Multiplicative.ofAdd 1) x = x)
    (hm : Module.finrank (ZMod 2) (ternaryMoving (binaryMulAutLinearEquiv V
      (MulAut.congr e (frattiniQuotientMulAut P (ψ (Multiplicative.ofAdd 1)))))) = 2) :
    HasNormalTwoFixedFrattiniPlane a G := by
  have hα : ψ (Multiplicative.ofAdd 1) ^ 3 = 1 := by
    rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
  have hp : IsPGroup 2 P := IsPGroup.of_card hP
  have hr := (displacementSubgroup_rank_card hp _ hα hfix e).1.trans hm
  exact ⟨P, hP, ψ, ⟨w⟩, hfix, hr⟩

/-- A marked rotation in a group with normal Sylow two-subgroup exhibits
membership in the counted split family. -/
theorem hasNormalTwoFixedFrattiniPlane_of_normal_sylow_two {G : FiniteGrp.{0}} {a : ℕ}
    (P : Sylow 2 G) [P.toSubgroup.Normal] (hG : Nat.card G = 3 * 2 ^ a)
    (z : G) (hz : orderOf z = 3)
    (hfix : ∀ x ∈ frattini P, MulAut.conjNormal (H := P.toSubgroup) z x = x)
    (hr : Group.rank (displacementSubgroup (MulAut.conjNormal (H := P.toSubgroup) z)) = 2) :
    HasNormalTwoFixedFrattiniPlane a G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP := (sylow_two_order_and_index_of_card_three_mul P hG).1
  let K := zpowers z
  have hK : Nat.card K = 3 := (Nat.card_zpowers z).trans hz
  have hcomp : P.toSubgroup.IsComplement' K := by
    apply isComplement'_of_coprime
    · rw [hP, hK, hG, mul_comm]
    · rw [hP, hK]
      exact (by decide : Nat.Coprime 2 3).pow_left _
  let u : K := ⟨z, mem_zpowers z⟩
  have hgen (y : K) : y ∈ zpowers u := by
    obtain ⟨n, hn⟩ := y.property
    exact ⟨n, Subtype.ext hn⟩
  let e : Multiplicative (ZMod 3) ≃* K := zmodMulEquivOfGenerator hgen hK
  let w := SemidirectProduct.mulEquivSubgroup hcomp
  let v := SemidirectProduct.congr' (φ₁ := (P.toSubgroup.normalizerMonoidHom).comp
    (inclusion (P.toSubgroup.normalizer_eq_top ▸ le_top))) (MulEquiv.refl P) e.symm
  let ψ := (MulAut.congr (MulEquiv.refl P)).toMonoidHom.comp
    ((P.toSubgroup.normalizerMonoidHom.comp
      (inclusion (P.toSubgroup.normalizer_eq_top ▸ le_top))).comp e.toMonoidHom)
  have hψ : ψ (Multiplicative.ofAdd 1) = MulAut.conjNormal (H := P.toSubgroup) z := by
    have he : e (Multiplicative.ofAdd 1) = u := zmodMulEquivOfGenerator_apply_ofAdd_one hgen hK
    ext x
    change ((e (Multiplicative.ofAdd 1) : K) : G) * (x : G) *
        ((e (Multiplicative.ofAdd 1) : K) : G)⁻¹ = z * (x : G) * z⁻¹
    rw [he]
  let A := FiniteGrp.of P
  let χ : Multiplicative (ZMod 3) →* MulAut A := ψ
  have hequiv : G ≃* A ⋊[χ] Multiplicative (ZMod 3) := w.symm.trans v
  refine ⟨A, hP, χ, ⟨hequiv⟩, ?_, ?_⟩
  · change ∀ x ∈ frattini P, ψ (Multiplicative.ofAdd 1) x = x
    rwa [hψ]
  · change Group.rank (displacementSubgroup (ψ (Multiplicative.ofAdd 1))) = 2
    rwa [hψ]

/-- Glue the Frattini subgroup of the moving factor to its image in the fixed group. -/
abbrev normalTwoPlaneGluing {A T : Type*} [Group A] [Group T]
    (φ : Multiplicative (ZMod 3) →* MulAut A) (j : frattini A →* T) :=
  ((A ⋊[φ] Multiplicative (ZMod 3)) × T) ⧸ normalClosure
    (Set.range fun x : frattini A =>
      ((⟨(x : A)⁻¹, 1⟩ : A ⋊[φ] Multiplicative (ZMod 3)), j x))

private theorem exists_normalTwoPlaneGluing_with_rotation {P A T : Type*} [Group P] [Group A] [Group T] [Finite P]
    (hP : IsPGroup 2 P) (ψ : Multiplicative (ZMod 3) →* MulAut P)
    (hfix : ∀ x ∈ frattini P, ψ (Multiplicative.ofAdd 1) x = x)
    (eD : displacementSubgroup (ψ (Multiplicative.ofAdd 1)) ≃* A)
    (eH : (ψ (Multiplicative.ofAdd 1)).toMonoidHom.eqLocus (MonoidHom.id P) ≃* T) :
    ∃ (φ : Multiplicative (ZMod 3) →* MulAut A) (j : frattini A →* T),
      φ (Multiplicative.ofAdd 1) =
        MulAut.congr eD (displacementSubgroupAction (ψ (Multiplicative.ofAdd 1))) ∧
      Nonempty ((P ⋊[ψ] Multiplicative (ZMod 3)) ≃* normalTwoPlaneGluing φ j) := by
  let C := Multiplicative (ZMod 3)
  let u : C := Multiplicative.ofAdd 1
  let α := ψ u
  let D := displacementSubgroup α
  let H := α.toMonoidHom.eqLocus (MonoidHom.id P)
  have hu3 : u ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    change (3 : ℕ) • (1 : ZMod 3) = 0
    decide
  have hα3 : α ^ 3 = 1 := by rw [← map_pow ψ, hu3, map_one]
  have hαpow (z : C) : ψ z = α ^ z.toAdd.val := by
    rw [← map_pow ψ]
    congr 1
    apply Multiplicative.toAdd.injective
    change z.toAdd = z.toAdd.val • (1 : ZMod 3)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hstable₀ (x : P) (hx : x ∈ D) : α x ∈ D := by
    change α x ∈ displacementSubgroup α
    rw [← displacementSubgroup_map_eq α]
    exact mem_map_of_mem α.toMonoidHom hx
  have hstable (z : C) (x : D) : ψ z x ∈ D := by
    rw [hαpow]
    generalize z.toAdd.val = k
    induction k with
    | zero => simpa only [pow_zero, MulAut.one_apply] using x.property
    | succ k ih => rw [pow_succ', MulAut.mul_apply]; exact hstable₀ _ ih
  have hfixed (z : C) (x : H) : ψ z x = x := by
    rw [hαpow]
    generalize z.toAdd.val = k
    induction k with
    | zero => rw [pow_zero, MulAut.one_apply]
    | succ k ih => rw [pow_succ', MulAut.mul_apply, ih]; exact x.property
  let φ₀ : C →* MulAut D :=
    { toFun := fun z =>
        { toFun := fun x => ⟨ψ z x, hstable z x⟩
          invFun := fun x => ⟨ψ z⁻¹ x, hstable z⁻¹ x⟩
          left_inv := fun x => Subtype.ext (by
            change ψ z⁻¹ (ψ z x) = (x : P)
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
          right_inv := fun x => Subtype.ext (by
            change ψ z (ψ z⁻¹ x) = (x : P)
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
          map_mul' := fun x y => Subtype.ext (map_mul (ψ z) (x : P) (y : P)) }
      map_one' := MulEquiv.ext fun x => Subtype.ext (by
        change ψ 1 x = (x : P)
        rw [map_one, MulAut.one_apply])
      map_mul' := fun z w => MulEquiv.ext fun x => Subtype.ext (by
        change ψ (z * w) x = ψ z (ψ w x)
        rw [map_mul, MulAut.mul_apply]) }
  let φ := (MulAut.congr eD).toMonoidHom.comp φ₀
  have hact (z : C) (x : A) : (eD.symm (φ z x) : P) = ψ z (eD.symm x) := by
    change (eD.symm (eD (φ₀ z (eD.symm x))) : P) = _
    rw [eD.symm_apply_apply]
    rfl
  have hcomm (x : D) (y : H) : Commute (y : P) (x : P) :=
    mem_centralizer_iff.mp (displacementSubgroup_le_centralizer_fixed hP α hα3 hfix x.property)
      y y.property
  let F : (A ⋊[φ] C) × T →* (P ⋊[ψ] C) :=
    { toFun := fun x => ⟨(eD.symm x.1.left : P) * (eH.symm x.2 : P), x.1.right⟩
      map_one' := SemidirectProduct.ext (by
        change (eD.symm 1 : P) * (eH.symm 1 : P) = 1
        rw [map_one eD.symm, map_one eH.symm, Subgroup.coe_one, Subgroup.coe_one, one_mul]) rfl
      map_mul' := fun x y => by
        refine SemidirectProduct.ext ?_ rfl
        change ((eD.symm (x.1.left * φ x.1.right y.1.left) : D) : P) *
          ((eH.symm (x.2 * y.2) : H) : P) =
            ((eD.symm x.1.left : P) * (eH.symm x.2 : P)) *
              ψ x.1.right ((eD.symm y.1.left : P) * (eH.symm y.2 : P))
        rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hact, map_mul, hfixed]
        simp only [mul_assoc]
        have hc : (eH.symm x.2 : P) * ψ x.1.right (eD.symm y.1.left) =
            ψ x.1.right (eD.symm y.1.left) * (eH.symm x.2 : P) :=
          (hcomm (φ₀ x.1.right (eD.symm y.1.left)) (eH.symm x.2)).eq
        rw [← mul_assoc (eH.symm x.2 : P), hc, mul_assoc] }
  let : D.Normal := displacementSubgroup_normal α
  have hsurj : Function.Surjective F := by
    intro x
    have hx : x.left ∈ D ⊔ H := by
      rw [sup_comm, fixed_sup_displacementSubgroup_eq_top hP α hα3 hfix]
      trivial
    obtain ⟨d, hd, h, hh, hdh⟩ := mem_sup_of_normal_left.mp hx
    refine ⟨(⟨eD ⟨d, hd⟩, x.right⟩, eH ⟨h, hh⟩), SemidirectProduct.ext ?_ rfl⟩
    change (eD.symm (eD ⟨d, hd⟩) : P) * (eH.symm (eH ⟨h, hh⟩) : P) = x.left
    rw [eD.symm_apply_apply, eH.symm_apply_apply]
    exact hdh
  have hpre (x : D) : eD x ∈ frattini A ↔ (x : P) ∈ H := by
    rw [← frattini_map_mulEquiv eD, ← displacementSubgroup_fixed_eq_frattini hP α hα3 hfix]
    constructor
    · rintro ⟨y, hy, he⟩
      exact eD.injective he ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  let j₀ : frattini A →* H :=
    { toFun := fun x => ⟨eD.symm x, (hpre (eD.symm x)).mp (by
        rw [eD.apply_symm_apply]
        exact x.property)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  let j := eH.toMonoidHom.comp j₀
  let S := Set.range fun x : frattini A =>
    ((⟨(x : A)⁻¹, 1⟩ : A ⋊[φ] C), j x)
  have hk : normalClosure S = F.ker := by
    apply le_antisymm
    · apply normalClosure_le_normal
      rintro _ ⟨x, rfl⟩
      apply MonoidHom.mem_ker.mpr
      refine SemidirectProduct.ext ?_ rfl
      change (eD.symm ((x : A)⁻¹) : P) * (eH.symm (eH (j₀ x)) : P) = 1
      rw [eH.symm_apply_apply, map_inv]
      exact inv_mul_cancel _
    · intro x hx
      have hx' : F x = 1 := hx
      have hmul : (eD.symm x.1.left : P) * (eH.symm x.2 : P) = 1 :=
        congrArg SemidirectProduct.left hx'
      have hright : x.1.right = 1 := congrArg SemidirectProduct.right hx'
      have he : (eD.symm x.1.left⁻¹ : P) = (eH.symm x.2 : P) := by
        rw [map_inv]
        exact inv_eq_of_mul_eq_one_right hmul
      have hm : x.1.left⁻¹ ∈ frattini A := by
        have hh : (eD.symm x.1.left⁻¹ : P) ∈ H := he.symm ▸ (eH.symm x.2).property
        simpa only [eD.apply_symm_apply] using (hpre (eD.symm x.1.left⁻¹)).mpr hh
      apply subset_normalClosure
      refine ⟨⟨x.1.left⁻¹, hm⟩, Prod.ext (SemidirectProduct.ext (inv_inv _) hright.symm) ?_⟩
      change eH (j₀ ⟨x.1.left⁻¹, hm⟩) = x.2
      apply eH.symm.injective
      rw [eH.symm_apply_apply]
      exact Subtype.ext he
  refine ⟨φ, j, ?_, ⟨((QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective F hsurj)).symm⟩⟩
  ext x
  rfl

/-- The displacement group, the fixed subgroup, the restricted action and
one gluing homomorphism determine the semidirect product. -/
theorem exists_normalTwoPlaneGluing {P A T : Type*} [Group P] [Group A] [Group T] [Finite P]
    (hP : IsPGroup 2 P) (ψ : Multiplicative (ZMod 3) →* MulAut P)
    (hfix : ∀ x ∈ frattini P, ψ (Multiplicative.ofAdd 1) x = x)
    (eD : displacementSubgroup (ψ (Multiplicative.ofAdd 1)) ≃* A)
    (eH : (ψ (Multiplicative.ofAdd 1)).toMonoidHom.eqLocus (MonoidHom.id P) ≃* T) :
    ∃ (φ : Multiplicative (ZMod 3) →* MulAut A) (j : frattini A →* T),
      Nonempty ((P ⋊[ψ] Multiplicative (ZMod 3)) ≃* normalTwoPlaneGluing φ j) := by
  obtain ⟨φ, j, _, e⟩ := exists_normalTwoPlaneGluing_with_rotation hP ψ hfix eD eH
  exact ⟨φ, j, e⟩

local instance planeMonoidHomFinite (A B : Type) [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

local instance planeMulAutFinite (A : Type) [Group A] [Finite A] : Finite (MulAut A) :=
  Finite.of_injective (fun f : MulAut A => (f : A → A)) DFunLike.coe_injective


open scoped Pointwise in
private theorem normalTwoPlaneGluing_replace_action {A T : Type} [Group A] [Group T] [Finite A]
    (hA : ¬ 9 ∣ Nat.card (MulAut A))
    (φ ψ : Multiplicative (ZMod 3) →* MulAut A) (hφ : φ ≠ 1) (hψ : ψ ≠ 1)
    (j : frattini A →* T) :
    ∃ j' : frattini A →* T, Nonempty (normalTwoPlaneGluing φ j ≃* normalTwoPlaneGluing ψ j') := by
  let C := Multiplicative (ZMod 3)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hC : Nat.card C = 3 := by simp [C]
  have hφi := injective_of_prime_card_of_ne_one hC φ hφ
  have hψi := injective_of_prime_card_of_ne_one hC ψ hψ
  obtain ⟨S, hS⟩ := exists_sylow_range_eq hC hA φ hφi
  obtain ⟨R, hR⟩ := exists_sylow_range_eq hC hA ψ hψi
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut A) S R
  have hmap := congrArg (fun U : Sylow 3 (MulAut A) => U.toSubgroup) ha
  rw [Sylow.coe_subgroup_smul, hS, hR] at hmap
  let χ := (MulAut.conj a).toMonoidHom.comp φ
  have hrange : χ.range = ψ.range := by
    dsimp only [χ]
    rw [MonoidHom.range_comp]
    exact hmap
  have hχi : Function.Injective χ := (MulAut.conj a).injective.comp hφi
  let e := (MonoidHom.ofInjective hχi).trans
    ((MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hψi).symm)
  have he (x : C) : ψ (e x) = MulAut.conj a (φ x) := by
    simp only [e, MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm]
    rfl
  let u := SemidirectProduct.congr (φ₁ := φ) (φ₂ := ψ) a e (fun x => by
    ext y
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, he x, MulAut.conj_apply,
      MulAut.mul_apply, MulAut.mul_apply]
    change a (φ x y) = a (φ x (a.symm (a y)))
    rw [MulEquiv.symm_apply_apply])
  let f := u.prodCongr (MulEquiv.refl T)
  let aF := ((frattini A).equivMapOfInjective a.toMonoidHom a.injective).trans
    (MulEquiv.subgroupCongr (frattini_map_mulEquiv a))
  let j' := j.comp aF.symm.toMonoidHom
  let S₁ := Set.range fun x : frattini A => ((⟨(x : A)⁻¹, 1⟩ : A ⋊[φ] C), j x)
  let S₂ := Set.range fun x : frattini A => ((⟨(x : A)⁻¹, 1⟩ : A ⋊[ψ] C), j' x)
  have hf (x : frattini A) :
      f ((⟨(x : A)⁻¹, 1⟩ : A ⋊[φ] C), j x) =
        ((⟨(aF x : A)⁻¹, 1⟩ : A ⋊[ψ] C), j' (aF x)) := by
    apply Prod.ext
    · apply SemidirectProduct.ext
      · change a ((x : A)⁻¹) = (aF x : A)⁻¹
        rw [map_inv]
        rfl
      · exact map_one e
    · change j x = j (aF.symm (aF x))
      rw [aF.symm_apply_apply]
  have hS : f '' S₁ = S₂ := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨aF x, (hf x).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨aF.symm y, rfl⟩, ?_⟩
      simpa only [MulEquiv.apply_symm_apply] using hf (aF.symm y)
  have hk : (normalClosure S₁).map f.toMonoidHom = normalClosure S₂ := by
    rw [map_normalClosure _ _ f.surjective]
    exact congrArg normalClosure hS
  exact ⟨j', ⟨QuotientGroup.congr _ _ f hk⟩⟩


private theorem exists_normalTwoPlaneGluing_representative {A : Type} [Group A] [Finite A]
    (hA : ¬ 9 ∣ Nat.card (MulAut A)) :
    ∃ ψ : Multiplicative (ZMod 3) →* MulAut A,
      ∀ {T : Type} [Group T] (φ : Multiplicative (ZMod 3) →* MulAut A), φ ≠ 1 →
        ∀ j : frattini A →* T, ∃ j' : frattini A →* T,
          Nonempty (normalTwoPlaneGluing φ j ≃* normalTwoPlaneGluing ψ j') := by
  classical
  by_cases h : ∃ ψ : Multiplicative (ZMod 3) →* MulAut A, ψ ≠ 1
  · obtain ⟨ψ, hψ⟩ := h
    exact ⟨ψ, fun φ hφ => normalTwoPlaneGluing_replace_action hA φ ψ hφ hψ⟩
  · exact ⟨1, fun φ hφ _ => (h ⟨φ, hφ⟩).elim⟩

private theorem gWith_le_of_normalTwoPlaneGluing_cover (P : FiniteGrp.{0} → Prop) {n b : ℕ}
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G →
      ∃ H : FiniteGrp.{0}, Nat.card H = 2 ^ b ∧ ∀ T : FiniteGrp.{0}, Nonempty (H ≃* T) →
        (∃ (φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (Fin 2 → ZMod 2)))
            (j : frattini (Multiplicative (Fin 2 → ZMod 2)) →* T),
              φ ≠ 1 ∧ Nonempty (G ≃* normalTwoPlaneGluing φ j)) ∨
        (∃ (φ : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2))
            (j : frattini (QuaternionGroup 2) →* T),
              φ ≠ 1 ∧ Nonempty (G ≃* normalTwoPlaneGluing φ j))) :
    gWith P n ≤ (1 + 2 ^ b) * g (2 ^ b) := by
  classical
  let V := Multiplicative (Fin 2 → ZMod 2)
  let Q := QuaternionGroup 2
  let C := Multiplicative (ZMod 3)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hV : Nat.card V = 4 := by
    change Nat.card (Multiplicative (Fin 2 → ZMod 2)) = _
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    rfl
  have hQ : Nat.card Q = 8 := by
    change Nat.card (QuaternionGroup 2) = _
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hVAut : ¬ 9 ∣ Nat.card (MulAut V) := by
    apply prime_sq_not_dvd_card_mulAut_of_fixed_divisor (p := 3)
      (by rw [hV]; decide) (by rw [hV]; decide)
    intro d hd hdiv hmod
    rw [hV] at hdiv hmod ⊢
    have hd4 := Nat.le_of_dvd (by decide : 0 < 4) hdiv
    change 4 % 3 = d % 3 at hmod
    omega
  obtain ⟨v, hv⟩ := exists_normalTwoPlaneGluing_representative hVAut
  obtain ⟨q, hq⟩ := exists_normalTwoPlaneGluing_representative
    (nine_not_dvd_card_mulAut_order_eight hQ)
  let X := (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ b} :
    Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})))
  let : Finite X := (classes_finite _).to_subtype
  let : Fintype X := Fintype.ofFinite X
  let F (x : X) : FiniteGrp.{0} := x.property.choose
  have hF (x : X) : Nat.card (F x) = 2 ^ b := x.property.choose_spec.1
  have hcls (x : X) : cls (F x) = x.val := x.property.choose_spec.2
  let (A T : Type) [Group A] [Group T] [Finite A] [Finite T]
      (φ : C →* MulAut A) (j : frattini A →* T) :
      Finite (normalTwoPlaneGluing φ j) := by
    let : Finite (A ⋊[φ] C) := Finite.of_equiv (A × C) SemidirectProduct.equivProd.symm
    infer_instance
  let I := Σ x : X, (frattini V →* F x) ⊕ (frattini Q →* F x)
  let code (i : I) :=
    match i.2 with
    | Sum.inl j => cls (FiniteGrp.of (normalTwoPlaneGluing v j))
    | Sum.inr j => cls (FiniteGrp.of (normalTwoPlaneGluing q j))
  have hsub : classesWith P n ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
    obtain ⟨H, hH, hrep⟩ := hcover G hG hp
    let x : X := ⟨cls H, H, hH, rfl⟩
    have he : Nonempty (H ≃* F x) := (cls_eq_iff H (F x)).mp (hcls x).symm
    rcases hrep (F x) he with ⟨φ, j, hφ, ⟨e⟩⟩ | ⟨φ, j, hφ, ⟨e⟩⟩
    · obtain ⟨j', ⟨e'⟩⟩ := hv φ hφ j
      exact ⟨⟨x, Sum.inl j'⟩, (cls_eq_iff _ _).mpr ⟨(e.trans e').symm⟩⟩
    · obtain ⟨j', ⟨e'⟩⟩ := hq φ hφ j
      exact ⟨⟨x, Sum.inr j'⟩, (cls_eq_iff _ _).mpr ⟨(e.trans e').symm⟩⟩
  let : Subsingleton (frattini V) := Finite.card_le_one_iff_subsingleton.mp
    card_frattini_binary_two_coordinates.le
  have hvglue (x : X) : Nat.card (frattini V →* F x) ≤ 1 := by
    apply Finite.card_le_one_iff_subsingleton.mpr
    refine ⟨fun f g => MonoidHom.ext fun t => ?_⟩
    rw [Subsingleton.elim t 1, map_one, map_one]
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hsub (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, (Nat.card (frattini V →* F x) + Nat.card (frattini Q →* F x)) := by
      simp only [I, Nat.card_sigma, Nat.card_sum]
    _ ≤ ∑ _x : X, (1 + 2 ^ b) := by
      apply sum_le_sum
      intro x _
      exact Nat.add_le_add (hvglue x)
        ((card_frattini_gluing_homs_le card_frattini_quaternion_two_le).trans_eq (hF x))
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      rfl

/-- With one moving plane and a pointwise fixed Frattini subgroup, each
fixed-subgroup class allows one elementary abelian model and at most
its order in quaternion gluing maps. -/
theorem gWith_normal_two_fixed_frattini_plane_le_sharp (a : ℕ) :
    gWith (HasNormalTwoFixedFrattiniPlane a) (3 * 2 ^ a) ≤
      (1 + 2 ^ (a - 2)) * g (2 ^ (a - 2)) := by
  apply gWith_le_of_normalTwoPlaneGluing_cover
  rintro G _ ⟨P, hP, ψ, ⟨w⟩, hfix, hr⟩
  let α := ψ (Multiplicative.ofAdd 1)
  let H := α.toMonoidHom.eqLocus (MonoidHom.id P)
  have hα : α ^ 3 = 1 := by
    dsimp only [α]
    rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
  have hp : IsPGroup 2 P := IsPGroup.of_card hP
  refine ⟨FiniteGrp.of H, card_fixed_of_displacement_rank_two hP α hα hfix hr, ?_⟩
  rintro T ⟨eH⟩
  have horder := (displacementSubgroup_rank_two_square hp α hα hfix hr).1
  have hnontrivial {A : Type} [Group A] (eD : displacementSubgroup α ≃* A)
      (φ : Multiplicative (ZMod 3) →* MulAut A)
      (hφ : φ (Multiplicative.ofAdd 1) = MulAut.congr eD (displacementSubgroupAction α)) :
      φ ≠ 1 := by
    intro h
    have he : MulAut.congr eD (displacementSubgroupAction α) = 1 := by
      rw [← hφ, h]
      rfl
    have hact : displacementSubgroupAction α = 1 :=
      (MulAut.congr eD).injective (he.trans (map_one _).symm)
    rw [hact, orderOf_one] at horder
    omega
  rcases (displacementSubgroup_rank_two_models hp α hα hfix hr).2 with hD | hD
  · obtain ⟨eD⟩ := hD
    obtain ⟨φ, j, hφ, ⟨e⟩⟩ := exists_normalTwoPlaneGluing_with_rotation hp ψ hfix eD eH
    exact Or.inl ⟨φ, j, hnontrivial eD φ hφ, ⟨w.trans e⟩⟩
  · obtain ⟨eD⟩ := hD
    obtain ⟨φ, j, hφ, ⟨e⟩⟩ := exists_normalTwoPlaneGluing_with_rotation hp ψ hfix eD eH
    exact Or.inr ⟨φ, j, hnontrivial eD φ hφ, ⟨w.trans e⟩⟩

/-- The one-moving-plane family is bounded by the fixed-subgroup count
times eighty times its order. -/
theorem gWith_normal_two_fixed_frattini_plane_le (a : ℕ) :
    gWith (HasNormalTwoFixedFrattiniPlane a) (3 * 2 ^ a) ≤
      80 * 2 ^ (a - 2) * g (2 ^ (a - 2)) :=
  (gWith_normal_two_fixed_frattini_plane_le_sharp a).trans
    (Nat.mul_le_mul_right _ (by have := Nat.two_pow_pos (a - 2); omega))

end Erdos1160

/-- info: 'Erdos1160.exists_normalTwoPlaneGluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normalTwoPlaneGluing

/-- info: 'Erdos1160.hasNormalTwoFixedFrattiniPlane_of_normal_sylow_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasNormalTwoFixedFrattiniPlane_of_normal_sylow_two

/-- info: 'Erdos1160.gWith_normal_two_fixed_frattini_plane_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_two_fixed_frattini_plane_le

/-- info: 'Erdos1160.gWith_normal_two_fixed_frattini_plane_le_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_two_fixed_frattini_plane_le_sharp
