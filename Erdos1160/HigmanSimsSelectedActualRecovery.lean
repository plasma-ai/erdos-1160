module

public import Erdos1160.HigmanSimsOrdinaryComparison
public import Erdos1160.HigmanSimsJacobiRecovery
public import Erdos1160.HigmanSimsCentralStripDifference
public import Erdos1160.SimsSelectedRelationCount

import Mathlib.Tactic.Group

/-!
# Recovering actual mixed coefficients from the selected relations
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup CyclicChartAttachment
open scoped BigOperators commutatorElement

variable {P G A : Type*} [Group P] [Group G] [CommGroup A]

/-- The two raw commutator conventions agree after a conjugation-invariant
comparison character. -/
theorem simsComparisonCommutator_inv_inv {R S : Subgroup P} [S.Normal]
    (hRS : ⁅R, ⊤⁆ ≤ S) (χ : S →* A)
    (hχ : ∀ (p : P) (s : S), χ (MulAut.conjNormal p s) = χ s)
    (u : R) (z : P) :
    χ (simsComparisonCommutator hRS u⁻¹ z⁻¹) =
      χ (simsComparisonCommutator hRS u z) := by
  have he : simsComparisonCommutator hRS u⁻¹ z⁻¹ =
      MulAut.conjNormal ((u : P) * z)⁻¹ (simsComparisonCommutator hRS u z) := by
    apply Subtype.ext
    simp only [simsComparisonCommutator, Subgroup.coe_inv, MulAut.conjNormal_apply,
      commutatorElement_def]
    group
  rw [he, hχ]

/-- At a fixed excess, agreement on the selected actual weight-two
commutators forces agreement with every paired ambient input.

Only the selected inverse-first commutator differences are assumed to
vanish. The comparison character supplies the two uses of Hall-Witt. -/
theorem ordinarySimsComparison_eq_one_of_selected [Finite G]
    (p : P →* G) (hp : Function.Surjective p) (hG : IsPGroup 2 G)
    (χ : SimsThirdComparisonSubgroup p →* A)
    (hχ : ∀ (t : P) (w : SimsThirdComparisonSubgroup p), χ (MulAut.conjNormal t w) = χ w)
    {s : ℕ} {I : Type*} (x : Fin s → P) (a b : I → Fin s) (hab : ∀ j, a j < b j)
    (B : Module.Basis I (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (p (x (a j))) (p (x (b j))))
    (hselected : ∀ k j, k ≤ b j →
      χ (simsComparisonCommutator (simsComparisonDerived_brackets p hp)
        (simsDerivedCommutator (x (a j))⁻¹ (x (b j))⁻¹)⁻¹ (x k)⁻¹) = 1) :
    ∀ (z : P) (u : commutator P),
      χ (simsComparisonCommutator (simsComparisonDerived_brackets p hp) u z) = 1 := by
  classical
  let W := OrdinarySecondQuotient G
  let π : commutator P →* W := simsOrdinarySecondProjection p hp
  let hRS := simsComparisonDerived_brackets p hp
  have hπ (u v : P) : π (simsDerivedCommutator u v) = ordinarySecondCommutator (p u) (p v) :=
    simsOrdinarySecondProjection_commutator p hp u v
  choose δ hδ using fun z : P => exists_simsComparisonSlice hRS χ hχ π
    (simsOrdinarySecondProjection_surjective p hp) (simsOrdinarySecondProjection_ker_le p hp) z
  have hcyc (u v z : P) :
      δ z (π (simsDerivedCommutator u v)) * δ u (π (simsDerivedCommutator v z)) *
        δ v (π (simsDerivedCommutator z u)) = 1 := by
    simp only [hδ]
    exact simsComparison_hallWitt le_rfl hRS χ hχ u v z
  have hs (k : Fin s) (j : I) (hj : k ≤ b j) :
      δ (x k) (ordinarySecondCommutator (p (x (a j))) (p (x (b j)))) = 1 := by
    calc
      _ = δ (x k) (π (simsDerivedCommutator (x (a j))⁻¹ (x (b j))⁻¹)) := by
        rw [hπ, map_inv, map_inv, ordinarySecondCommutator_inv_inv]
      _ = χ (simsComparisonCommutator hRS
          (simsDerivedCommutator (x (a j))⁻¹ (x (b j))⁻¹) (x k)) := hδ _ _
      _ = χ (simsComparisonCommutator hRS
          (simsDerivedCommutator (x (a j))⁻¹ (x (b j))⁻¹)⁻¹ (x k)⁻¹) :=
        (simsComparisonCommutator_inv_inv hRS χ hχ _ _).symm
      _ = 1 := hselected k j hj
  have hcore (k : Fin s) (v : W) : δ (x k) v = 1 := by
    have hz := ordinarySimsMixed_eq_zero_of_selected hG (p ∘ x)
      (fun i => (δ (x i)).toAdditive) a b B hB hab
      (fun i j h => congrArg Additive.ofMul (hs i j h)) (fun i j _ => by
        have hc := hcyc (x (a j)) (x (b j)) (x i)
        rw [hπ, hπ, hπ] at hc
        exact congrArg Additive.ofMul hc)
    exact congrArg Additive.toMul (hz k (Additive.ofMul v))
  have hgen := ordinarySimsDefiningBasis_generates hG (p ∘ x ∘ a) (p ∘ x ∘ b) B hB
  intro z u
  have he : δ z = 1 := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨j, rfl⟩
    change δ z (ordinarySecondCommutator (p (x (a j))) (p (x (b j)))) = 1
    rw [← hπ]
    simpa only [hcore, mul_one] using hcyc (x (a j)) (x (b j)) z
  exact (hδ z u).symm.trans (DFunLike.congr_fun he (π u))

/-- Conjugation invariance on the paired marks extends to the paired group
that they generate. -/
theorem simsComparisonCharacter_conj_of_generators {S : Subgroup P} [S.Normal]
    {J : Type*} (χ : S →* A) (mark : J → P) (hgen : closure (Set.range mark) = ⊤)
    (hmark : ∀ j v, χ (MulAut.conjNormal (mark j) v) = χ v) :
    ∀ t v, χ (MulAut.conjNormal t v) = χ v := by
  let H : Subgroup P :=
    { carrier := {t | ∀ v : S, χ (MulAut.conjNormal t v) = χ v}
      one_mem' := by
        change ∀ v : S, χ (MulAut.conjNormal 1 v) = χ v
        intro v
        simp only [map_one, MulAut.one_apply]
      mul_mem' := by
        intro t u ht hu
        change ∀ v : S, χ (MulAut.conjNormal t v) = χ v at ht
        change ∀ v : S, χ (MulAut.conjNormal u v) = χ v at hu
        change ∀ v : S, χ (MulAut.conjNormal (t * u) v) = χ v
        intro v
        rw [map_mul, MulAut.mul_apply, ht, hu]
      inv_mem' := by
        intro t ht
        change ∀ v : S, χ (MulAut.conjNormal t v) = χ v at ht
        change ∀ v : S, χ (MulAut.conjNormal t⁻¹ v) = χ v
        intro v
        have he := ht ((MulAut.conjNormal t).symm v)
        rw [MulEquiv.apply_symm_apply] at he
        rw [map_inv, MulAut.inv_apply]
        exact he.symm }
  have he : closure (Set.range mark) ≤ H := by
    rw [closure_le]
    rintro _ ⟨j, rfl⟩
    exact hmark j
  rw [hgen] at he
  exact fun t => he (mem_top t)

/-- The actual defining block order supplies the flattened selection used
by the strip-coefficient comparison. -/
theorem exists_simsSelectedOrder {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) (l : List V) :
    let d (n : ℕ) := Module.finrank (ZMod 2) (simsBracketPrefix β l n)
    ∃ e : SimsDefiningIndex β l ≃ Fin (d l.length),
      (∀ k : Fin l.length, d k.val ≤ d l.length) ∧
      ∀ k : Fin l.length, ∀ j : SimsDefiningIndex β l, k ≤ j.1 ↔ d k.val ≤ (e j).val := by
  let d (n : ℕ) := Module.finrank (ZMod 2) (simsBracketPrefix β l n)
  obtain ⟨e, he⟩ := exists_simsDefiningOrder β l
  refine ⟨e, fun k => ?_, simsDefiningOrder_selected_iff β l e he⟩
  have hspan : simsPrefix (ZMod 2) l k.val ≤ simsPrefix (ZMod 2) l l.length := by
    apply Submodule.span_mono
    intro v hv
    exact List.mem_reverse.mpr
      (List.take_subset_take_left l.reverse k.isLt.le (List.mem_reverse.mp hv))
  exact Submodule.finrank_mono (Submodule.map₂_le_map₂ hspan hspan)

/-- Recover all actual mixed strip coefficients from the selected cells of
the flattened order. The first component counts exactly those cells. -/
theorem ordinarySimsStripCoefficients_eq_of_selectedOrder [Finite G]
    {T : Type*} [Group T] (p : P →* G) (hp : Function.Surjective p) (hG : IsPGroup 2 G)
    (f₀ f₁ : SimsThirdComparisonSubgroup p →* T)
    {K : Subgroup T} (hK : K ≤ center T) (hmatch : ∀ v, f₁ v / f₀ v ∈ K)
    {J : Type*} (mark : J → P) (hgen : closure (Set.range mark) = ⊤)
    (c : J → MulAut T)
    (h₀ : ∀ j v, f₀ (MulAut.conjNormal (mark j) v) = c j (f₀ v))
    (h₁ : ∀ j v, f₁ (MulAut.conjNormal (mark j) v) = c j (f₁ v))
    (hc : ∀ j (v : K), c j (v : T) = (v : T))
    {s r : ℕ} {I : Type*} (x : Fin s → P) (a b : I → Fin s) (hab : ∀ j, a j < b j)
    (B : Module.Basis I (ZMod 2) (OrdinaryLeadingSpace G))
    (hB : ∀ j, B j = ordinaryCommutatorClass (p (x (a j))) (p (x (b j))))
    (e : I ≃ Fin r) (d : Fin s → ℕ) (hd : ∀ k, d k ≤ r)
    (he : ∀ k j, k ≤ b j ↔ d k ≤ (e j).val)
    (hselected : ∀ q : {q : Fin s × Fin r // d q.1 ≤ q.2.val},
      let j := e.symm q.val.2
      let v := simsComparisonCommutator (simsComparisonDerived_brackets p hp)
        (simsDerivedCommutator (x (a j))⁻¹ (x (b j))⁻¹)⁻¹ (x q.val.1)⁻¹
      f₁ v = f₀ v) :
    Nat.card {q : Fin s × Fin r // d q.1 ≤ q.2.val} = ∑ k, (r - d k) ∧
      ∀ (z : P) (u : commutator P),
        let v := simsComparisonCommutator (simsComparisonDerived_brackets p hp) u z
        f₁ v = f₀ v := by
  let : CommGroup K :=
    { (inferInstance : Group K) with
      mul_comm := fun a b => Subtype.ext (mem_center_iff.mp (hK b.property) (a : T)) }
  let χ := simsCentralStripDifference hK f₀ f₁ hmatch
  have hχ := simsComparisonCharacter_conj_of_generators χ mark hgen (fun j v => by
    apply Subtype.ext
    change f₁ (MulAut.conjNormal (mark j) v) / f₀ (MulAut.conjNormal (mark j) v) = f₁ v / f₀ v
    rw [h₀, h₁, ← map_div]
    exact hc j ⟨_, hmatch v⟩)
  have h := ordinarySimsComparison_eq_one_of_selected p hp hG χ hχ x a b hab B hB
    (fun k j hj => by
      let q : {q : Fin s × Fin r // d q.1 ≤ q.2.val} :=
        ⟨(k, e j), (he k j).mp hj⟩
      have hs := hselected q
      apply Subtype.ext
      change f₁ _ / f₀ _ = (1 : T)
      apply div_eq_one.mpr
      simpa only [q, e.symm_apply_apply] using hs)
  exact ⟨card_simsSelectedRelations d hd, fun z u =>
    div_eq_one.mp (congrArg Subtype.val (h z u))⟩

end Erdos1160.Higman
