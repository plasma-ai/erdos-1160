module

public import Erdos1160.OrderFourAndSix
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Sylow

/-!
# An upper bound for the number of groups of order twelve

A nonnormal Sylow three subgroup gives an embedding in the symmetric group
on four cosets whose image has index two. A normal Sylow three subgroup
splits over a group of order four. Counting the actions on the cyclic
three subgroup bounds the number of isomorphism classes.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Three := Multiplicative (ZMod 3)
private abbrev Four := Multiplicative (ZMod 4)
private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

private theorem order_twelve_models (G : Type) [Group G] [Finite G] (hG : Nat.card G = 12) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
      (∃ φ : Four →* MulAut Three, Nonempty (G ≃* Three ⋊[φ] Four)) ∨
      (∃ φ : Klein →* MulAut Three, Nonempty (G ≃* Three ⋊[φ] Klein)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  have hP : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, hG]
    decide +kernel
  by_cases hPN : (P : Subgroup G).Normal
  · let Q : Sylow 2 G := Classical.choice inferInstance
    have hQ : Nat.card Q = 4 := by
      rw [Q.card_eq_multiplicity, hG]
      decide +kernel
    have hC : Nat.card Three = 3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let e := mulEquivOfPrimeCardEq hP hC
    have hc : (P : Subgroup G).IsComplement' (Q : Subgroup G) :=
      Subgroup.isComplement'_of_coprime (by rw [hP, hQ, hG]) (by rw [hP, hQ]; decide)
    let f := SemidirectProduct.mulEquivSubgroup hc
    rcases order_four_models Q hQ with h | h
    · obtain ⟨j⟩ := h
      exact Or.inr (Or.inl ⟨_, ⟨f.symm.trans (SemidirectProduct.congr' e j)⟩⟩)
    · obtain ⟨j⟩ := h
      exact Or.inr (Or.inr ⟨_, ⟨f.symm.trans (SemidirectProduct.congr' e j)⟩⟩)
  · let H : Subgroup G := P
    have hindex := H.card_mul_index
    rw [hP, hG] at hindex
    have hquot : Nat.card (G ⧸ H) = 4 := by
      rw [← H.index_eq_card]
      omega
    let e : G ⧸ H ≃ Fin 4 := (Finite.equivFin (G ⧸ H)).trans (finCongr hquot)
    let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
    have hf : Function.Injective f := e.permCongrHom.injective.comp
      (injective_coset_action_of_prime_card H Nat.prime_three hP hPN)
    let fRange := MonoidHom.ofInjective hf
    have hcard : Nat.card f.range = 12 := (Nat.card_congr fRange.toEquiv).symm.trans hG
    have hindexRange := f.range.card_mul_index
    rw [hcard, Nat.card_perm, Nat.card_fin] at hindexRange
    have hAlt : f.range = alternatingGroup (Fin 4) := Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by
      change 12 * f.range.index = 24 at hindexRange
      omega)
    exact Or.inl ⟨fRange.trans (MulEquiv.subgroupCongr hAlt)⟩

private theorem card_hom_four_le {G : Type} [Group G] [Finite G] :
    Nat.card (Four →* G) ≤ Nat.card G := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Four)
  exact Nat.card_le_card_of_injective (fun f : Four →* G => f x) fun f h he =>
    (MonoidHom.eq_iff_eq_on_generator (fun y => by rw [hx]; exact Subgroup.mem_top y) f h).mpr he

private theorem card_hom_klein_le {G : Type} [Group G] [Finite G] :
    Nat.card (Klein →* G) ≤ Nat.card G * Nat.card G := by
  let x : Klein := Multiplicative.ofAdd ((1 : ZMod 2), 0)
  let y : Klein := Multiplicative.ofAdd ((0 : ZMod 2), 1)
  have hcases : ∀ z : Klein, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by
    decide +kernel
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun f : Klein →* G => (f x, f y)) ?_
  intro f h he
  have hx : f x = h x := congrArg Prod.fst he
  have hy : f y = h y := congrArg Prod.snd he
  apply MonoidHom.ext
  intro z
  rcases hcases z with rfl | rfl | rfl | rfl
  · rw [map_one, map_one]
  · exact hx
  · exact hy
  · rw [map_mul, map_mul, hx, hy]

/-- At most seven isomorphism classes of groups have order twelve. -/
theorem g_twelve_le_seven : g 12 ≤ 7 := by
  let : Finite (MulAut Three) := Finite.of_injective
    (fun e : MulAut Three => (e : Three → Three)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] : Finite (D →* MulAut Three) := Finite.of_injective
    (fun φ : D →* MulAut Three => (φ : D → MulAut Three)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : D →* MulAut Three) : Finite (Three ⋊[φ] D) :=
    Finite.of_equiv (Three × D) SemidirectProduct.equivProd.symm
  let M := Unit ⊕ (Four →* MulAut Three) ⊕ (Klein →* MulAut Three)
  let model : M → FiniteGrp.{0} := fun m =>
    match m with
    | Sum.inl _ => FiniteGrp.of (alternatingGroup (Fin 4))
    | Sum.inr (Sum.inl φ) => FiniteGrp.of (Three ⋊[φ] Four)
    | Sum.inr (Sum.inr φ) => FiniteGrp.of (Three ⋊[φ] Klein)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 12} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_twelve_models G hG with h | ⟨φ, h⟩ | ⟨φ, h⟩
    · exact ⟨Sum.inl (), (cls_eq_iff G _).mpr h |>.symm⟩
    · exact ⟨Sum.inr (Sum.inl φ), (cls_eq_iff G _).mpr h |>.symm⟩
    · exact ⟨Sum.inr (Sum.inr φ), (cls_eq_iff G _).mpr h |>.symm⟩
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut Three) = 2 := by
    rw [IsCyclic.card_mulAut, hThree]
    decide
  have hfour := card_hom_four_le (G := MulAut Three)
  have hklein := card_hom_klein_le (G := MulAut Three)
  rw [hAut] at hfour hklein
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 12}).ncard ≤ 7
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 7 := by simp only [M, Nat.card_sum, Nat.card_unique]; omega

end Erdos1160
