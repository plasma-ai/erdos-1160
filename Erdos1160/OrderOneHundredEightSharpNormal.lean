module

public import Erdos1160.OrderOneHundredEightNormalBound
import all Erdos1160.TernaryFrattini

@[expose] public section

set_option autoImplicit false

open scoped BigOperators MatrixGroups

namespace Erdos1160

/-- A finite list of actions up to automorphisms of the source and conjugation in the target. -/
def HasConjugateActionChart (H A : Type*) [Group H] [Group A] (k : ℕ) : Prop :=
  ∃ chart : Fin k → H →* A, ∀ φ : H →* A,
    ∃ (i : Fin k) (a : A) (u : MulAut H), φ = (MulAut.conj a).toMonoidHom.comp ((chart i).comp u.toMonoidHom)

theorem HasConjugateActionChart.congr_target {H A B : Type*} [Group H] [Group A] [Group B]
    {k : ℕ} (e : A ≃* B) (h : HasConjugateActionChart H A k) :
    HasConjugateActionChart H B k := by
  obtain ⟨chart, hchart⟩ := h
  refine ⟨fun i => e.toMonoidHom.comp (chart i), fun φ => ?_⟩
  obtain ⟨i, a, u, hu⟩ := hchart (e.symm.toMonoidHom.comp φ)
  refine ⟨i, e a, u, MonoidHom.ext fun x => ?_⟩
  have hx := congrArg e (DFunLike.congr_fun hu x)
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    MulAut.conj_apply, map_mul, map_inv] using hx

private theorem actionChart_of_card_le {H A : Type*} [Group H] [Group A] [Finite (H →* A)]
    {k : ℕ} (h : Nat.card (H →* A) ≤ k) : HasConjugateActionChart H A k := by
  classical
  let e : (H →* A) ≃ Fin (Nat.card (H →* A)) := Finite.equivFin _
  let chart (i : Fin k) : H →* A := if hi : i.val < Nat.card (H →* A) then e.symm ⟨i.val, hi⟩ else 1
  refine ⟨chart, fun φ => ⟨Fin.castLE h (e φ), 1, 1, ?_⟩⟩
  have he : chart (Fin.castLE h (e φ)) = φ := by
    dsimp only [chart, Fin.val_castLE]
    rw [dite_eq_left (e φ).isLt, e.symm_apply_apply]
  rw [he]
  ext x
  simp

private abbrev CyclicFour := Multiplicative (ZMod 4)
private abbrev KleinFour := Multiplicative (ZMod 2 × ZMod 2)

private theorem exists_action_chart_sylow_two_dim_le_one {P : Type*} [Group P] [Finite P]
    [Fact (Nat.Prime 2)] (S : Sylow 2 (MulAut P)) {d : ℕ} (hd : d ≤ 1)
    (hP : IsPGroup 3 P) (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod 3)) :
    HasConjugateActionChart CyclicFour S 5 ∧ HasConjugateActionChart KleinFour S 6 := by
  obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding hP S e
  have hS : Nat.card S ≤ 2 :=
    (Nat.card_le_card_of_injective _ (Subtype.val_injective.comp hf)).trans
      (card_ternary_gl_le_two_of_dim_le_one d hd)
  let : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let (H : Type) [Group H] [Finite H] : Finite (H →* S) :=
    Finite.of_injective (fun φ : H →* S => (φ : H → S)) DFunLike.coe_injective
  have hsq : Nat.card {s : S // s ^ 2 = 1} ≤ 2 :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hS
  exact ⟨actionChart_of_card_le ((card_cyclicFour_actions_le.trans hS).trans (by decide)),
    actionChart_of_card_le (card_kleinFour_actions_le.trans
      ((Nat.pow_le_pow_left hsq 2).trans (by decide)))⟩

private theorem semidirect_model_of_action_chart {P H : Type*} [Group P] [Finite P] [Group H]
    {S : Subgroup (MulAut P)} {k : ℕ} {chart : Fin k → H →* S}
    (hchart : ∀ φ : H →* S, ∃ (i : Fin k) (a : S) (u : MulAut H),
      φ = (MulAut.conj a).toMonoidHom.comp ((chart i).comp u.toMonoidHom)) (φ : H →* S) :
    ∃ i, Nonempty (P ⋊[S.subtype.comp φ] H ≃* P ⋊[S.subtype.comp (chart i)] H) := by
  obtain ⟨i, a, u, rfl⟩ := hchart φ
  refine ⟨i, ⟨SemidirectProduct.congr a.val⁻¹ u (fun x => ?_)⟩⟩
  change (a.val⁻¹ : MulAut P) * ((MulAut.conj a ((chart i) (u x)) : S) : MulAut P) =
    ((chart i) (u x)).val * a.val⁻¹
  rw [MulAut.conj_apply]
  change a.val⁻¹ * (a.val * ((chart i) (u x)).val * a.val⁻¹) = _
  group

private def HasSplitFourModels (P : FiniteGrp.{0}) (k l : ℕ) : Prop :=
  (∃ F : Fin k → CyclicFour →* MulAut P, ∀ φ : CyclicFour →* MulAut P,
    ∃ i, Nonempty (P ⋊[φ] CyclicFour ≃* P ⋊[F i] CyclicFour)) ∧
  (∃ F : Fin l → KleinFour →* MulAut P, ∀ φ : KleinFour →* MulAut P,
    ∃ i, Nonempty (P ⋊[φ] KleinFour ≃* P ⋊[F i] KleinFour))

private theorem split_four_models_of_action_charts {P : FiniteGrp.{0}}
    [Fact (Nat.Prime 2)] (S : Sylow 2 (MulAut P)) {k l : ℕ}
    (hC : HasConjugateActionChart CyclicFour S k)
    (hK : HasConjugateActionChart KleinFour S l) : HasSplitFourModels P k l := by
  have hp (H : Type) [Group H] {b : ℕ} (hH : IsPGroup 2 H)
      (h : HasConjugateActionChart H S b) :
      ∃ F : Fin b → H →* MulAut P, ∀ φ : H →* MulAut P,
        ∃ i, Nonempty (P ⋊[φ] H ≃* P ⋊[F i] H) := by
    obtain ⟨chart, hchart⟩ := h
    let T : Subgroup (MulAut P) := S
    refine ⟨fun i => T.subtype.comp (chart i), fun φ => ?_⟩
    obtain ⟨ψ, ⟨v⟩⟩ := semidirect_has_sylow_action hH S φ
    obtain ⟨i, ⟨w⟩⟩ := semidirect_model_of_action_chart hchart ψ
    exact ⟨i, ⟨v.trans w⟩⟩
  exact ⟨hp CyclicFour (IsPGroup.of_card (n := 2) (by simp [CyclicFour])) hC,
    hp KleinFour (IsPGroup.of_card (n := 2) (by simp [KleinFour])) hK⟩

private theorem HasConjugateActionChart.mono {H A : Type*} [Group H] [Group A]
    {k l : ℕ} (h : HasConjugateActionChart H A k) (hkl : k ≤ l) :
    HasConjugateActionChart H A l := by
  obtain ⟨F, hF⟩ := h
  let C (i : Fin l) : H →* A := if hi : i.val < k then F ⟨i.val, hi⟩ else 1
  refine ⟨C, fun φ => ?_⟩
  obtain ⟨i, a, u, hu⟩ := hF φ
  refine ⟨Fin.castLE hkl i, a, u, ?_⟩
  have he : C (Fin.castLE hkl i) = F i := by simp [C, i.isLt]
  rwa [he]

private theorem HasSplitFourModels.of_action_charts_small {P : FiniteGrp.{0}}
    [Fact (Nat.Prime 2)] (S : Sylow 2 (MulAut P))
    (hC : HasConjugateActionChart CyclicFour S 5) (hK : HasConjugateActionChart KleinFour S 6) :
    HasSplitFourModels P 10 11 ∧
      (¬ Nonempty (P ≃* elementaryTernaryTwentySeven) → HasSplitFourModels P 5 6) :=
  ⟨split_four_models_of_action_charts S (hC.mono (by decide)) (hK.mono (by decide)),
    fun _ => split_four_models_of_action_charts S hC hK⟩

private noncomputable def ternary_vector_mulAut_equiv_gl (d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod 3)) ≃* GL (Fin d) (ZMod 3) := by
  let f := ternaryMulAutToLinearEquiv d
  have hf : Function.Surjective f := by
    intro a
    refine ⟨a.toAddEquiv.toMultiplicative, ?_⟩
    ext x
    rfl
  let g := (Matrix.GeneralLinearGroup.toLin (n := Fin d) (R := ZMod 3)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) (Fin d → ZMod 3))
  exact (MulEquiv.ofBijective f ⟨ternaryMulAutToLinearEquiv_injective d, hf⟩).trans g.symm

private theorem actionCharts_order_twenty_seven
    (h₂ : ∃ T : Sylow 2 (GL (Fin 2) (ZMod 3)), ∀ U : Subgroup T,
      HasConjugateActionChart CyclicFour U 5 ∧ HasConjugateActionChart KleinFour U 6)
    (h₃ : ∃ T : Sylow 2 (GL (Fin 3) (ZMod 3)),
      HasConjugateActionChart CyclicFour T 10 ∧ HasConjugateActionChart KleinFour T 11)
    (P : FiniteGrp.{0}) (hP : Nat.card P = 27) :
    HasSplitFourModels P 10 11 ∧
      (¬ Nonempty (P ≃* elementaryTernaryTwentySeven) → HasSplitFourModels P 5 6) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut P) := default
  have hPgroup : IsPGroup 3 P := IsPGroup.of_card (n := 3) hP
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hPgroup
  obtain ⟨hd, he⟩ := order_twenty_seven_frattini_dimension hP e
  by_cases hsmall : d ≤ 1
  · obtain ⟨hC, hK⟩ := exists_action_chart_sylow_two_dim_le_one S hsmall hPgroup e
    exact HasSplitFourModels.of_action_charts_small S hC hK
  have h23 : d = 2 ∨ d = 3 := by omega
  rcases h23 with rfl | rfl
  · obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding hPgroup S e
    obtain ⟨T', hT'⟩ := h₂
    let g := (T.equiv T').toMonoidHom.comp f
    let u := MonoidHom.ofInjective (f := g) ((T.equiv T').injective.comp hf)
    obtain ⟨hC, hK⟩ := hT' g.range
    exact HasSplitFourModels.of_action_charts_small S
      (hC.congr_target u.symm) (hK.congr_target u.symm)
  · obtain ⟨v⟩ := he rfl
    obtain ⟨T, hC, hK⟩ := h₃
    let f := (MulAut.congr v).trans (ternary_vector_mulAut_equiv_gl 3)
    let T' := S.mapSurjective (f := f.toMonoidHom) f.surjective
    let u : S ≃* T' := f.subgroupMap S
    let w := (u.trans (T'.equiv T)).symm
    exact ⟨split_four_models_of_action_charts S (hC.congr_target w) (hK.congr_target w),
      fun hn => (hn ⟨v⟩).elim⟩

/-- Small conjugacy charts for the ternary Sylow two groups bound the normal-three family. -/
theorem gWith_normal_order_twenty_seven_le_sixty_five
    (h₂ : ∃ T : Sylow 2 (GL (Fin 2) (ZMod 3)), ∀ U : Subgroup T,
      HasConjugateActionChart (Multiplicative (ZMod 4)) U 5 ∧ HasConjugateActionChart (Multiplicative (ZMod 2 × ZMod 2)) U 6)
    (h₃ : ∃ T : Sylow 2 (GL (Fin 3) (ZMod 3)),
      HasConjugateActionChart (Multiplicative (ZMod 4)) T 10 ∧ HasConjugateActionChart (Multiplicative (ZMod 2 × ZMod 2)) T 11) :
    gWith HasNormalOrderTwentySeven 108 ≤ 65 := by
  classical
  let X := cls '' {G : FiniteGrp.{0} | Nat.card G = 27}
  let : Fintype X := (classes_finite 27).fintype
  let P (x : X) : FiniteGrp.{0} := x.property.choose
  have hp (x : X) : Nat.card (P x) = 27 := x.property.choose_spec.1
  have hcls (x : X) : cls (P x) = x.val := x.property.choose_spec.2
  let y : X := ⟨cls elementaryTernaryTwentySeven, elementaryTernaryTwentySeven,
    elementaryTernaryTwentySeven_card, rfl⟩
  have hy (x : X) : Nonempty (P x ≃* elementaryTernaryTwentySeven) ↔ x = y := by
    rw [← cls_eq_iff, hcls x]
    change x.val = y.val ↔ x = y
    exact Subtype.ext_iff.symm
  let k (x : X) := if x = y then 10 else 5
  let l (x : X) := if x = y then 11 else 6
  have hrep (x : X) : HasSplitFourModels (P x) (k x) (l x) := by
    obtain ⟨hE, hne⟩ := actionCharts_order_twenty_seven h₂ h₃ (P x) (hp x)
    by_cases h : x = y
    · simpa only [k, l, ite_eq_left h] using hE
    · simpa only [k, l, ite_eq_right h] using hne (fun he => h ((hy x).mp he))
  choose F hF using fun x => (hrep x).1
  choose G hG using fun x => (hrep x).2
  let A (x : X) := Fin (k x) ⊕ Fin (l x)
  let (H : Type) [Group H] [Finite H] (x : X) (φ : H →* MulAut (P x)) : Finite (P x ⋊[φ] H) :=
    Finite.of_equiv (P x × H) SemidirectProduct.equivProd.symm
  let model (s : Σ x : X, A x) := match s.2 with
    | .inl i => cls (FiniteGrp.of (P s.1 ⋊[F s.1 i] CyclicFour))
    | .inr i => cls (FiniteGrp.of (P s.1 ⋊[G s.1 i] KleinFour))
  have hsub : classesWith HasNormalOrderTwentySeven 108 ⊆ Set.range model := by
    rintro _ ⟨E, ⟨hE, N, hN, hcard⟩, rfl⟩
    let : N.Normal := hN
    obtain ⟨P', hP', hsplit⟩ := order_one_hundred_eight_normal_three_split E hE N hcard
    let x : X := ⟨cls P', P', hP', rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff P' (P x)).mp (hcls x).symm
    rcases hsplit with ⟨φ, ⟨e⟩⟩ | ⟨φ, ⟨e⟩⟩
    · let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl CyclicFour)
      obtain ⟨i, ⟨w⟩⟩ := hF x ((MulAut.congr u).toMonoidHom.comp φ)
      exact ⟨⟨x, Sum.inl i⟩, (cls_eq_iff _ _).2 ⟨(e.trans (v.trans w)).symm⟩⟩
    · let v := SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl KleinFour)
      obtain ⟨i, ⟨w⟩⟩ := hG x ((MulAut.congr u).toMonoidHom.comp φ)
      exact ⟨⟨x, Sum.inr i⟩, (cls_eq_iff _ _).2 ⟨(e.trans (v.trans w)).symm⟩⟩
  have hsize (x : X) : Nat.card (A x) = 11 + if x = y then 10 else 0 := by
    change Nat.card (Fin (k x) ⊕ Fin (l x)) = _
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
    by_cases h : x = y <;> simp [k, l, h]
  have hcard : Fintype.card X = 5 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact g_twenty_seven
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range model)
    _ ≤ Nat.card (Σ x : X, A x) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ x : X, Nat.card (A x) := Nat.card_sigma
    _ = ∑ x : X, (11 + if x = y then 10 else 0) := Finset.sum_congr rfl fun x _ => hsize x
    _ = 65 := by simp [Finset.sum_add_distrib, hcard]

end Erdos1160

/--
info: 'Erdos1160.gWith_normal_order_twenty_seven_le_sixty_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_order_twenty_seven_le_sixty_five
