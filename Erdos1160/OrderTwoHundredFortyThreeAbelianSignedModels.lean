module

public import Erdos1160.AbelianOrderEightyOneModels
public import Erdos1160.AbelianProductSignedChart
public import Erdos1160.AbelianProductChartIso
public import Erdos1160.CentralCubeBasis

/-!
# Groups of order 243 with a central abelian quotient

Independent inversions of the cyclic generators normalize each block of power and commutator
coordinates. In the elementary quotient, the last three lifts have trivial cubes.
-/

@[expose] public section

namespace Erdos1160

private abbrev NormalizedParameters := Fin 2 × (AbelianProductPair 4 → Fin 3)

private def normalizedChartParameters (a : NormalizedParameters) : AbelianProductParameters 4
  | .inl i => if i = 0 then a.1.castLE (by decide) else 0
  | .inr j => a.2 j

private def canonicalBlock : List (Fin 3) → Bool
  | [] => true
  | a :: rest => if a = 0 then canonicalBlock rest else a == 1

private def canonicalChart {d : ℕ} (a : AbelianProductParameters d) : Bool :=
  (List.finRange d).all fun i => canonicalBlock (a (.inl i) ::
    (List.finRange d).filterMap fun j =>
      if h : j < i then some (a (.inr ⟨(j, i), h⟩)) else none)

private abbrev ReducedParameters (d : ℕ) :=
  {a : AbelianProductParameters d // canonicalChart a = true}

private abbrev ReducedElementary :=
  {a : NormalizedParameters // canonicalChart (normalizedChartParameters a) = true}

private abbrev AbelianChartIndex :=
  ReducedParameters 1 ⊕ (ReducedParameters 2 ⊕ (ReducedParameters 2 ⊕
    (ReducedParameters 3 ⊕ ReducedElementary)))

private def HasAbelianChart (i : AbelianChartIndex) (G : FiniteGrp.{0}) : Prop :=
  match i with
  | .inl a => HasAbelianProductChart G ![81] a.val
  | .inr (.inl a) => HasAbelianProductChart G ![27, 3] a.val
  | .inr (.inr (.inl a)) => HasAbelianProductChart G ![9, 9] a.val
  | .inr (.inr (.inr (.inl a))) => HasAbelianProductChart G ![9, 3, 3] a.val
  | .inr (.inr (.inr (.inr a))) =>
    HasAbelianProductChart G (fun _ : Fin 4 => 3) (normalizedChartParameters a.val)

set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

private theorem abelianChartIndex_card : Nat.card AbelianChartIndex = 442 := by
  have h1 : Nat.card (ReducedParameters 1) = 2 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have h2 : Nat.card (ReducedParameters 2) = 10 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have h3 : Nat.card (ReducedParameters 3) = 140 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have he : Nat.card ReducedElementary = 280 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  simp only [AbelianChartIndex, Nat.card_sum, h1, h2, h3, he]

private theorem reduced_chart_exists {d : ℕ} {m : Fin d → ℕ} {G : Type*} [Group G]
    {a : AbelianProductParameters d} (ha : HasAbelianProductChart G m a)
    (hs : ∃ s : Fin d → Bool, canonicalChart (signedAbelianProductParameters s a) = true) :
    ∃ b : ReducedParameters d, HasAbelianProductChart G m b.val := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨⟨_, hs⟩, ha.signed s⟩

private def signedElementary (s : Fin 4 → Bool) (a : NormalizedParameters) :
    NormalizedParameters :=
  (a.1, fun p => signedAbelianProductParameters s (normalizedChartParameters a) (.inr p))

private theorem reduced_elementary_exists {G : Type*} [Group G] {a : NormalizedParameters}
    (ha : HasAbelianProductChart G (fun _ : Fin 4 => 3) (normalizedChartParameters a)) :
    ∃ b : ReducedElementary,
      HasAbelianProductChart G (fun _ : Fin 4 => 3) (normalizedChartParameters b.val) := by
  have hex : ∀ a : NormalizedParameters, ∃ s : Fin 4 → Bool,
      s 0 = false ∧ canonicalChart (normalizedChartParameters (signedElementary s a)) = true := by
    decide +kernel
  obtain ⟨s, hs, hb⟩ := hex a
  refine ⟨⟨_, hb⟩, ?_⟩
  have he : normalizedChartParameters (signedElementary s a) =
      signedAbelianProductParameters s (normalizedChartParameters a) := by
    funext j
    rcases j with i | p
    · by_cases hi : i = 0
      · subst i
        change _ = (if s 0 then _ else _)
        rw [hs]
        rfl
      · cases h : s i <;> simp [normalizedChartParameters, signedAbelianProductParameters,
          hi, h, signedCoordinate]
    · rfl
  rw [he]
  exact ha.signed s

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
    have hs : ∀ a : AbelianProductParameters 1, ∃ s : Fin 1 → Bool,
        canonicalChart (signedAbelianProductParameters s a) = true := by decide +kernel
    obtain ⟨a, ha⟩ := reduced_chart_exists ha (hs a)
    exact ⟨.inl a, ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hchart e
    have hs : ∀ a : AbelianProductParameters 2, ∃ s : Fin 2 → Bool,
        canonicalChart (signedAbelianProductParameters s a) = true := by decide +kernel
    obtain ⟨a, ha⟩ := reduced_chart_exists ha (hs a)
    exact ⟨.inr (.inl a), ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hchart e
    have hs : ∀ a : AbelianProductParameters 2, ∃ s : Fin 2 → Bool,
        canonicalChart (signedAbelianProductParameters s a) = true := by decide +kernel
    obtain ⟨a, ha⟩ := reduced_chart_exists ha (hs a)
    exact ⟨.inr (.inr (.inl a)), ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hchart e
    have hs : ∀ a : AbelianProductParameters 3, ∃ s : Fin 3 → Bool,
        canonicalChart (signedAbelianProductParameters s a) = true := by decide +kernel
    obtain ⟨a, ha⟩ := reduced_chart_exists ha (hs a)
    exact ⟨.inr (.inr (.inr (.inl a))), ha⟩
  · obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := exists_normalized_abelianChart hz hzcentral _ (hmap e).1 (hmap e).2
    obtain ⟨a, ha⟩ := reduced_elementary_exists ha
    exact ⟨.inr (.inr (.inr (.inr a))), ha⟩

/-- At most 442 models cover the abelian central quotient case for groups of order 243. -/
theorem exists_orderTwoHundredFortyThreeAbelianSignedModels :
    ∃ model : Fin 442 → FiniteGrp.{0},
      ∀ (G : FiniteGrp.{0}) (K : Subgroup G) [K.Normal],
        Nat.card G = 243 → Nat.card K = 3 → K ≤ Subgroup.center G →
          (∀ a b : G ⧸ K, a * b = b * a) → ∃ i, Nonempty (G ≃* model i) := by
  classical
  let e : AbelianChartIndex ≃ Fin 442 := (Finite.equivFin _).trans (finCongr abelianChartIndex_card)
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

/-- info: 'Erdos1160.exists_orderTwoHundredFortyThreeAbelianSignedModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_orderTwoHundredFortyThreeAbelianSignedModels
