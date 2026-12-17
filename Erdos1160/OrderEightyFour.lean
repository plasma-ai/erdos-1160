module

public import Erdos1160.Classes
import all Erdos1160.OrderTwelve
import all Erdos1160.OrderTwelveActionsOnSeven
import Erdos1160.KleinActionOnThree
import Erdos1160.PrimeCofactor

/-!
# Counting groups of order eighty-four

The Sylow seven subgroup is normal. For each order-twelve complement
model, count the actions on the group of order seven. Nontrivial
Klein-four twists give a single complement model.
-/

@[expose] public section

namespace Erdos1160

/-- At most twenty-seven groups have order eighty-four up to isomorphism. -/
theorem g_eighty_four_le_twenty_seven : g 84 ≤ 27 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let (D : Type) [Group D] [Finite D] : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  let (D A : Type) [Group D] [Group A] [Finite D] [Finite A] : Finite (D →* A) :=
    Finite.of_injective (fun f : D →* A => (f : D → A)) DFunLike.coe_injective
  let (D Q : Type) [Group D] [Group Q] [Finite D] [Finite Q]
      (φ : Q →* MulAut D) : Finite (D ⋊[φ] Q) :=
    Finite.of_equiv (D × Q) SemidirectProduct.equivProd.symm
  obtain ⟨ψ, hψ, hKlein⟩ := exists_klein_action_on_three_model
  let FourTwist := {ϕ : Four →* MulAut Three // ϕ ≠ 1}
  let FourActions (r : FourTwist) := (Three ⋊[r.val] Four) →* Target84
  let FourSplit := Three ⋊[(1 : Four →* MulAut Three)] Four
  let KleinSplit := Three ⋊[(1 : Klein →* MulAut Three)] Klein
  let KleinTwisted := Three ⋊[ψ] Klein
  let Alt := alternatingGroup (Fin 4)
  let M := (Alt →* Target84) ⊕
    (((FourSplit →* Target84) ⊕ Sigma FourActions) ⊕
      ((KleinSplit →* Target84) ⊕ (KleinTwisted →* Target84)))
  let model : M → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of (CyclicPrime 7 ⋊[φ] Alt)
    | Sum.inr (Sum.inl (Sum.inl φ)) => FiniteGrp.of (CyclicPrime 7 ⋊[φ] FourSplit)
    | Sum.inr (Sum.inl (Sum.inr ⟨r, φ⟩)) => FiniteGrp.of (CyclicPrime 7 ⋊[φ] (Three ⋊[r.val] Four))
    | Sum.inr (Sum.inr (Sum.inl φ)) => FiniteGrp.of (CyclicPrime 7 ⋊[φ] KleinSplit)
    | Sum.inr (Sum.inr (Sum.inr φ)) => FiniteGrp.of (CyclicPrime 7 ⋊[φ] KleinTwisted)
  have hcount : ∀ d : Fin 13, (d : ℕ) ∣ 12 → (d : ℕ) ≡ 1 [MOD 7] → (d : ℕ) = 1 := by
    decide +kernel
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 84} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hNor, hN⟩ := exists_normal_prime_of_unique_sylow_count Nat.prime_seven
      (m := 12) (by decide) (fun d hd hm =>
        hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm) hG
    let : N.Normal := hNor
    have hidx : N.index = 12 := by
      have h := N.card_mul_index
      rw [hG, hN] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hc : Nat.card K = 12 := hK.symm.index_eq_card.symm.trans hidx
    have h7 : Nat.card (CyclicPrime 7) = 7 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let eN : N ≃* CyclicPrime 7 := mulEquivOfPrimeCardEq hN h7
    let e := (SemidirectProduct.mulEquivSubgroup hK).symm
    rcases order_twelve_models K hc with hAlt | ⟨φ, ⟨u⟩⟩ | ⟨φ, ⟨u⟩⟩
    · obtain ⟨u⟩ := hAlt
      exact ⟨Sum.inl _,
        ((cls_eq_iff G _).mpr ⟨e.trans (SemidirectProduct.congr' eN u)⟩).symm⟩
    · by_cases ht : φ = 1
      · subst φ
        exact ⟨Sum.inr (Sum.inl (Sum.inl _)),
          ((cls_eq_iff G _).mpr ⟨e.trans (SemidirectProduct.congr' eN u)⟩).symm⟩
      · exact ⟨Sum.inr (Sum.inl (Sum.inr ⟨⟨φ, ht⟩, _⟩)),
          ((cls_eq_iff G _).mpr ⟨e.trans (SemidirectProduct.congr' eN u)⟩).symm⟩
    · by_cases ht : φ = 1
      · subst φ
        exact ⟨Sum.inr (Sum.inr (Sum.inl _)),
          ((cls_eq_iff G _).mpr ⟨e.trans (SemidirectProduct.congr' eN u)⟩).symm⟩
      · obtain ⟨v⟩ := hKlein φ ht
        exact ⟨Sum.inr (Sum.inr (Sum.inr _)),
          ((cls_eq_iff G _).mpr ⟨e.trans (SemidirectProduct.congr' eN (u.trans v))⟩).symm⟩
  have hA : Nat.card (Alt →* Target84) ≤ 3 := card_alternating_four_actions_on_seven_le
  have hF : Nat.card (FourSplit →* Target84) ≤ 6 :=
    card_trivial_twist_actions_on_seven_le 1 card_four_actions_on_seven_le
  have hT : Nat.card (Sigma FourActions) ≤ 2 := by
    let : Fintype FourTwist := Fintype.ofFinite _
    have hsmall : Nat.card FourTwist ≤ 1 := card_four_nontrivial_twists_le
    calc
      _ = ∑ r : FourTwist, Nat.card (FourActions r) := Nat.card_sigma
      _ ≤ ∑ _r : FourTwist, 2 := Finset.sum_le_sum fun r _ =>
        card_nontrivial_twist_actions_on_seven_le r.val r.property card_four_actions_on_seven_le
      _ ≤ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
        exact Nat.mul_le_mul_right 2 hsmall
  have hK₀ : Nat.card (KleinSplit →* Target84) ≤ 12 :=
    card_trivial_twist_actions_on_seven_le 1 card_klein_actions_on_seven_le
  have hK₁ : Nat.card (KleinTwisted →* Target84) ≤ 4 :=
    card_nontrivial_twist_actions_on_seven_le ψ hψ card_klein_actions_on_seven_le
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 84}).ncard ≤ 27
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 27 := by simp only [M, Nat.card_sum]; omega

/-- info: 'Erdos1160.g_eighty_four_le_twenty_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_eighty_four_le_twenty_seven

end Erdos1160
