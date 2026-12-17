module

public import Erdos1160.OddHallQuotientCatalog
public import Erdos1160.PrimeCubeQuotient
public import Erdos1160.TernaryFrattini
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.IntervalCases

/-!
# A finite catalog for the solvable quotients at odd part nine or fifteen
-/

@[expose] public section

namespace Erdos1160

local instance smallOddCoreCatalogPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance smallOddCoreCatalogPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem card_aut_sylow_two_le_of_nine {A : Type} [Group A] [Finite A]
    (hA : Nat.card A = 9) (S : Sylow 2 (MulAut A)) : Nat.card S ≤ 16 := by
  have hAthree : IsPGroup 3 A := IsPGroup.of_card (n := 2) hA
  obtain ⟨d, ⟨e⟩⟩ := frattini_ternary_coordinates hAthree
  have hd : d ≤ 2 := by
    have hc : Nat.card (A ⧸ frattini A) = 3 ^ d := by
      rw [Nat.card_congr e.toEquiv]
      change Nat.card (Fin d → ZMod 3) = _
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hdiv := (frattini A).card_quotient_dvd_card
    rw [hc, hA] at hdiv
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdiv
  obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding hAthree S e
  have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod 3)) ∣ 48 := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
    interval_cases d <;> decide +kernel
  obtain ⟨b, hb⟩ := S.isPGroup'.exists_card_eq
  have hdiv : 2 ^ b ∣ 48 := hb ▸ (Subgroup.card_dvd_of_injective f hf).trans
    ((T : Subgroup _).card_subgroup_dvd_card.trans hgl)
  have hcop : (2 ^ b).Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left b
  exact hb ▸ Nat.le_of_dvd (by decide) (hcop.dvd_of_dvd_mul_right (show 2 ^ b ∣ 16 * 3 from hdiv))

private theorem card_aut_sylow_two_le_of_fifteen {A : Type} [Group A] [Finite A]
    (hA : Nat.card A = 15) (S : Sylow 2 (MulAut A)) : Nat.card S ≤ 16 := by
  let : IsCyclic A := isCyclic_of_card_fifteen hA
  have h : Nat.card (MulAut A) = 8 := by
    rw [IsCyclic.card_mulAut, hA]
    decide +kernel
  have hS := (S : Subgroup (MulAut A)).card_subgroup_dvd_card
  rw [h] at hS
  exact (Nat.le_of_dvd (by decide) hS).trans (by decide)

private theorem card_oddHallCatalog_subgroups_le {A : Type} [Finite A] [Group A]
    (S : Sylow 2 (MulAut A)) : Nat.card (Subgroup S) ≤ 2 ^ Nat.card S := by
  classical
  let : Finite (MulAut A) := Finite.of_injective (fun f : MulAut A => (f : A → A)) DFunLike.coe_injective
  let : Fintype S := Fintype.ofFinite S
  have h := Nat.card_le_card_of_injective (fun U : Subgroup S => (U : Set S)) SetLike.coe_injective
  rw [Nat.card_eq_fintype_card (α := Set S), Fintype.card_set, Fintype.card_eq_nat_card] at h
  exact h

private abbrev CyclicNine := Multiplicative (ZMod 9)
private abbrev ElementaryNine := Multiplicative (ZMod 3 × ZMod 3)
private abbrev CyclicFifteen := Multiplicative (ZMod 15)

private theorem card_cyclic_nine : Nat.card CyclicNine = 9 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem card_elementary_nine : Nat.card ElementaryNine = 9 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

private theorem card_cyclic_fifteen : Nat.card CyclicFifteen = 15 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The solvable groups with trivial normal 2-core at a fixed odd part nine
or fifteen are covered by one finite list of at most `2 ^ 17` models. -/
theorem exists_smallOddCoreCatalog {q : ℕ} (hq : q = 9 ∨ q = 15) :
    ∃ (I : Type) (_ : Finite I) (M : I → FiniteGrp.{0}), Nat.card I ≤ 2 ^ 17 ∧
      ∀ (a : ℕ) (G : FiniteGrp.{0}), Nat.card G = 2 ^ a * q → Group.IsSolvable G →
        (∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) →
        ∃ i : I, Nonempty (G ≃* M i) := by
  classical
  rcases hq with rfl | rfl
  · let : Finite (MulAut CyclicNine) :=
      Finite.of_injective (fun f : MulAut CyclicNine => (f : CyclicNine → CyclicNine)) DFunLike.coe_injective
    let : Finite (MulAut ElementaryNine) :=
      Finite.of_injective (fun f : MulAut ElementaryNine => (f : ElementaryNine → ElementaryNine))
        DFunLike.coe_injective
    let S : Sylow 2 (MulAut CyclicNine) := default
    let T : Sylow 2 (MulAut ElementaryNine) := default
    let : Finite (Subgroup S) := Finite.of_injective (fun U : Subgroup S => (U : Set S)) SetLike.coe_injective
    let : Finite (Subgroup T) := Finite.of_injective (fun U : Subgroup T => (U : Set T)) SetLike.coe_injective
    refine ⟨Subgroup S ⊕ Subgroup T, inferInstance,
      Sum.elim (oddHallCatalogModel S) (oddHallCatalogModel T), ?_, ?_⟩
    · rw [Nat.card_sum]
      have hS := (card_oddHallCatalog_subgroups_le S).trans
        (Nat.pow_le_pow_right (by decide) (card_aut_sylow_two_le_of_nine card_cyclic_nine S))
      have hT := (card_oddHallCatalog_subgroups_le T).trans
        (Nat.pow_le_pow_right (by decide) (card_aut_sylow_two_le_of_nine card_elementary_nine T))
      exact (Nat.add_le_add hS hT).trans_eq (by decide)
    · intro a G hG hsol hcore
      let : Group.IsSolvable G := hsol
      obtain ⟨H, hN, hH, _, hc⟩ :=
        exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inl rfl) hG hcore
      let : H.Normal := hN
      rcases mulEquiv_prime_square_models (p := 3) Nat.prime_three hH with he | he
      · obtain ⟨e⟩ := he
        obtain ⟨U, he⟩ := exists_mulEquiv_oddHallCatalogModel S H hG hH (by decide) hc e
        exact ⟨Sum.inl U, he⟩
      · obtain ⟨e⟩ := he
        obtain ⟨U, he⟩ := exists_mulEquiv_oddHallCatalogModel T H hG hH (by decide) hc e
        exact ⟨Sum.inr U, he⟩
  · let : Finite (MulAut CyclicFifteen) :=
      Finite.of_injective (fun f : MulAut CyclicFifteen => (f : CyclicFifteen → CyclicFifteen))
        DFunLike.coe_injective
    let S : Sylow 2 (MulAut CyclicFifteen) := default
    let : Finite (Subgroup S) := Finite.of_injective (fun U : Subgroup S => (U : Set S)) SetLike.coe_injective
    refine ⟨Subgroup S, inferInstance, oddHallCatalogModel S, ?_, ?_⟩
    · exact (card_oddHallCatalog_subgroups_le S).trans
        (Nat.pow_le_pow_right (by decide) ((card_aut_sylow_two_le_of_fifteen card_cyclic_fifteen S).trans (by decide)))
    · intro a G hG hsol hcore
      let : Group.IsSolvable G := hsol
      obtain ⟨H, hN, hH, _, hc⟩ :=
        exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hG hcore
      let : H.Normal := hN
      let : IsCyclic H := isCyclic_of_card_fifteen hH
      let e : H ≃* CyclicFifteen := mulEquivOfCyclicCardEq (hH.trans card_cyclic_fifteen.symm)
      exact exists_mulEquiv_oddHallCatalogModel S H hG hH (by decide) hc e

/-- The number of classes of solvable groups with trivial normal 2-core at
any order of odd part nine or fifteen is at most `2 ^ 17`. -/
theorem gWith_solvable_smallOdd_coreFree_le {a q : ℕ} (hq : q = 9 ∨ q = 15) :
    gWith (fun G => Group.IsSolvable G ∧
      ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) (2 ^ a * q) ≤ 2 ^ 17 := by
  obtain ⟨I, hI, M, hcard, hcover⟩ := exists_smallOddCoreCatalog hq
  let : Finite I := hI
  have hsub : classesWith (fun G => Group.IsSolvable G ∧
      ∀ N : Subgroup G, N.Normal → IsPGroup 2 N → N = ⊥) (2 ^ a * q) ⊆ Set.range (cls ∘ M) := by
    rintro _ ⟨G, ⟨hG, hsol, hcore⟩, rfl⟩
    obtain ⟨i, hi⟩ := hcover a G hG hsol hcore
    exact ⟨i, ((cls_eq_iff G (M i)).mpr hi).symm⟩
  exact ((Set.ncard_le_ncard hsub (Set.finite_range _)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)).trans hcard

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_smallOdd_coreFree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_smallOdd_coreFree_le
