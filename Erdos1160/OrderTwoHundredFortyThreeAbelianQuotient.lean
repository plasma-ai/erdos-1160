module

public import Erdos1160.AbelianOrderEightyOneModels
public import Erdos1160.AbelianProductChartIso
public import Erdos1160.CentralCubeBasis

/-!
# Groups of order 243 with a central abelian quotient

The four nonelementary quotient types contribute 3, 27, 27 and 729
charts. In the elementary quotient, a basis can reduce the cube
coordinates to one binary choice, with six commutator coordinates.
-/

@[expose] public section

namespace Erdos1160

private abbrev NormalizedParameters := Fin 2 × (AbelianProductPair 4 → Fin 3)

private def normalizedChartParameters (a : NormalizedParameters) : AbelianProductParameters 4
  | .inl i => if i = 0 then a.1.castLE (by decide) else 0
  | .inr j => a.2 j

private abbrev AbelianChartIndex :=
  AbelianProductParameters 1 ⊕ (AbelianProductParameters 2 ⊕ (AbelianProductParameters 2 ⊕
    (AbelianProductParameters 3 ⊕ NormalizedParameters)))

private def HasAbelianChart (i : AbelianChartIndex) (G : FiniteGrp.{0}) : Prop :=
  match i with
  | .inl a => HasAbelianProductChart G ![81] a
  | .inr (.inl a) => HasAbelianProductChart G ![27, 3] a
  | .inr (.inr (.inl a)) => HasAbelianProductChart G ![9, 9] a
  | .inr (.inr (.inr (.inl a))) => HasAbelianProductChart G ![9, 3, 3] a
  | .inr (.inr (.inr (.inr a))) => HasAbelianProductChart G (fun _ : Fin 4 => 3) (normalizedChartParameters a)

private theorem abelianChartIndex_card : Nat.card AbelianChartIndex = 2244 := by
  have h1 : Nat.card (AbelianProductPair 1) = 0 := by rw [Nat.card_eq_fintype_card]; decide
  have h2 : Nat.card (AbelianProductPair 2) = 1 := by rw [Nat.card_eq_fintype_card]; decide
  have h3 : Nat.card (AbelianProductPair 3) = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have h4 : Nat.card (AbelianProductPair 4) = 6 := by rw [Nat.card_eq_fintype_card]; decide
  simp only [AbelianChartIndex, AbelianProductParameters, NormalizedParameters, Nat.card_sum,
    Nat.card_prod, Nat.card_fun, Nat.card_fin, h1, h2, h3, h4]
  decide

private theorem abelianChart_iso (i : AbelianChartIndex) {G H : FiniteGrp.{0}}
    (hG : HasAbelianChart i G) (hH : HasAbelianChart i H) : Nonempty (G ≃* H) := by
  rcases i with a | a | a | a | a <;> exact nonempty_mulEquiv_of_abelianProduct_chart hG hH

private theorem exists_normalized_abelianChart {G : Type*} [Group G] {z : G}
    (hz : orderOf z = 3) (hcentral : ∀ t, Commute z t)
    (π : G →* AbelianProduct (fun _ : Fin 4 => 3)) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.zpowers z) :
    ∃ a : NormalizedParameters,
      HasAbelianProductChart G (fun _ : Fin 4 => 3) (normalizedChartParameters a) := by
  obtain ⟨e, x, a, hx, hpow⟩ := exists_normalized_cube_lifts_four π hπ z hz hker hcentral
  let τ := e.toMonoidHom.comp π
  have hτ : Function.Surjective τ := e.surjective.comp hπ
  have hker' : τ.ker = Subgroup.zpowers z := by
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, hker]
  have hx' (i : Fin 4) : τ (x i) = abelianProductGenerator (fun _ : Fin 4 => 3) i := hx i
  choose b hb using fun j : AbelianProductPair 4 =>
    exists_abelianProduct_parameter hz hker' x hx' (Sum.inr j)
  refine ⟨(a, b), z, τ, x, hz, hcentral, hτ, hker', hx', ?_⟩
  rintro (i | j)
  · simp only [abelianProductRelator, map_pow, FreeGroup.lift_apply_of, normalizedChartParameters]
    rw [hpow]
    split_ifs <;> rfl
  · exact hb j

private theorem order243_abelianChart_exists (G : FiniteGrp.{0}) (K : Subgroup G) [K.Normal]
    (hG : Nat.card G = 243) (hK : Nat.card K = 3) (hcentral : K ≤ Subgroup.center G)
    (hab : ∀ a b : G ⧸ K, a * b = b * a) : ∃ i, HasAbelianChart i G := by
  have hQ : Nat.card (G ⧸ K) = 81 := by
    have h := K.card_mul_index
    rw [hK, hG, K.index_eq_card] at h
    omega
  let : CommGroup (G ⧸ K) := { (inferInstance : Group (G ⧸ K)) with mul_comm := hab }
  obtain ⟨z, hz, hzcentral, hzpowers⟩ := central_order_three_generator K hK hcentral
  have hmap {d : ℕ} {m : Fin d → ℕ} (e : G ⧸ K ≃* AbelianProduct m) :
      Function.Surjective (e.toMonoidHom.comp (QuotientGroup.mk' K)) ∧
        (e.toMonoidHom.comp (QuotientGroup.mk' K)).ker = Subgroup.zpowers z := by
    constructor
    · exact e.surjective.comp (QuotientGroup.mk'_surjective K)
    · rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk', hzpowers]
  have hchart {d : ℕ} {m : Fin d → ℕ} (e : G ⧸ K ≃* AbelianProduct m) :
      ∃ a, HasAbelianProductChart G m a :=
    exists_abelianProduct_chart hz hzcentral _ (hmap e).1 (hmap e).2
  rcases exists_orderEightyOne_abelian_product (G ⧸ K) hQ with he | he | he | he | he
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hchart e
    exact ⟨.inl a, ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hchart e
    exact ⟨.inr (.inl a), ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hchart e
    exact ⟨.inr (.inr (.inl a)), ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hchart e
    exact ⟨.inr (.inr (.inr (.inl a))), ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := exists_normalized_abelianChart hz hzcentral _ (hmap e).1 (hmap e).2
    exact ⟨.inr (.inr (.inr (.inr a))), ha⟩

/-- At most 2244 models cover the abelian central quotient case for groups of order 243. -/
theorem exists_orderTwoHundredFortyThreeAbelianQuotientModels :
    ∃ model : Fin 2244 → FiniteGrp.{0},
      ∀ (G : FiniteGrp.{0}) (K : Subgroup G) [K.Normal],
        Nat.card G = 243 → Nat.card K = 3 → K ≤ Subgroup.center G →
          (∀ a b : G ⧸ K, a * b = b * a) → ∃ i, Nonempty (G ≃* model i) := by
  classical
  let e : AbelianChartIndex ≃ Fin 2244 := (Finite.equivFin _).trans (finCongr abelianChartIndex_card)
  let representative (i : AbelianChartIndex) :=
    if h : ∃ G : FiniteGrp.{0}, HasAbelianChart i G then h.choose else FiniteGrp.of PUnit
  refine ⟨fun j => representative (e.symm j), ?_⟩
  intro G K _ hG hK hcentral hab
  obtain ⟨i, hi⟩ := order243_abelianChart_exists G K hG hK hcentral hab
  have h : ∃ H : FiniteGrp.{0}, HasAbelianChart i H := ⟨G, hi⟩
  refine ⟨e i, ?_⟩
  have heq : representative (e.symm (e i)) = h.choose := by
    rw [e.symm_apply_apply]
    exact dite_eq_left h
  exact (congrArg (fun H : FiniteGrp.{0} => Nonempty (G ≃* H)) heq).mpr
    (abelianChart_iso i hi h.choose_spec)

end Erdos1160

/-- info: 'Erdos1160.exists_orderTwoHundredFortyThreeAbelianQuotientModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_orderTwoHundredFortyThreeAbelianQuotientModels
