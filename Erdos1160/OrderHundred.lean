module

public import Erdos1160.OrderFourAndSix
public import Erdos1160.PrimeSquareAndFifteen
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.OrderHundredKleinActions
import Erdos1160.OrderHundredQuarticActions
import Erdos1160.SylowCore
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# An upper bound for groups of order one hundred

The Sylow five subgroup is normal. Its complement has order four, so the
count splits into cyclic and Klein four actions on each of the two groups
of order twenty-five.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev CyclicFour := Multiplicative (ZMod 4)
private abbrev KleinFour := Multiplicative (ZMod 2 × ZMod 2)
private abbrev CyclicTwentyFive := Multiplicative (ZMod 25)
private abbrev Plane := Multiplicative (ZMod 5 × ZMod 5)

private noncomputable def cyclicTwentyFiveAut : MulAut CyclicTwentyFive ≃* (ZMod 25)ˣ :=
  cast (congrArg (fun n => MulAut CyclicTwentyFive ≃* (ZMod n)ˣ) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]))
    (IsCyclic.mulAutMulEquiv CyclicTwentyFive)

private abbrev Roots (k : ℕ) := {u : ZMod 25 // u ^ k = 1}

private noncomputable def encodeRoot {k : ℕ} (e : MulAut CyclicTwentyFive) (he : e ^ k = 1) :
    Roots k := ⟨cyclicTwentyFiveAut e, by
      have h := congrArg cyclicTwentyFiveAut he
      rw [map_pow, map_one] at h
      exact congrArg Units.val h⟩

private theorem eq_of_encodeRoot_eq {k : ℕ} {e f : MulAut CyclicTwentyFive}
    {he : e ^ k = 1} {hf : f ^ k = 1} (h : encodeRoot e he = encodeRoot f hf) : e = f :=
  cyclicTwentyFiveAut.injective (Units.ext (congrArg Subtype.val h))

private theorem card_cyclic_four_cyclic_twenty_five_actions_le :
    Nat.card (CyclicFour →* MulAut CyclicTwentyFive) ≤ 4 := by
  let x : CyclicFour := Multiplicative.ofAdd 1
  have hgen (y : CyclicFour) : y ∈ Subgroup.zpowers x := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective y.toAdd
    exact ⟨n, Multiplicative.toAdd.injective (by simpa [x] using hn)⟩
  have hpow : x ^ 4 = 1 := by decide +kernel
  let encode (φ : CyclicFour →* MulAut CyclicTwentyFive) : Roots 4 :=
    encodeRoot (φ x) (by rw [← map_pow, hpow, map_one])
  have hcard : Fintype.card (Roots 4) = 4 := by decide +kernel
  calc
    _ ≤ Nat.card (Roots 4) := Nat.card_le_card_of_injective encode fun φ ψ h =>
      (MonoidHom.eq_iff_eq_on_generator hgen φ ψ).2 (eq_of_encodeRoot_eq h)
    _ = 4 := Nat.card_eq_fintype_card.trans hcard

private theorem card_klein_four_cyclic_twenty_five_actions_le :
    Nat.card (KleinFour →* MulAut CyclicTwentyFive) ≤ 4 := by
  let x : KleinFour := Multiplicative.ofAdd ((1 : ZMod 2), 0)
  let y : KleinFour := Multiplicative.ofAdd ((0 : ZMod 2), 1)
  have hx : x ^ 2 = 1 := by decide +kernel
  have hy : y ^ 2 = 1 := by decide +kernel
  have hcases : ∀ z : KleinFour, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by decide +kernel
  let encode (φ : KleinFour →* MulAut CyclicTwentyFive) : Roots 2 × Roots 2 :=
    (encodeRoot (φ x) (by rw [← map_pow, hx, map_one]),
      encodeRoot (φ y) (by rw [← map_pow, hy, map_one]))
  have hinj : Function.Injective encode := by
    intro φ ψ h
    have h₁ : φ x = ψ x := cyclicTwentyFiveAut.injective
      (Units.ext (congrArg (fun a : Roots 2 × Roots 2 => a.1.val) h))
    have h₂ : φ y = ψ y := cyclicTwentyFiveAut.injective
      (Units.ext (congrArg (fun a : Roots 2 × Roots 2 => a.2.val) h))
    apply MonoidHom.ext
    intro z
    rcases hcases z with rfl | rfl | rfl | rfl
    · rw [map_one, map_one]
    · exact h₁
    · exact h₂
    · rw [map_mul, map_mul, h₁, h₂]
  have hcard : Fintype.card (Roots 2) = 2 := by decide +kernel
  calc
    _ ≤ Nat.card (Roots 2 × Roots 2) := Nat.card_le_card_of_injective encode hinj
    _ = 4 := by rw [Nat.card_prod, Nat.card_eq_fintype_card, hcard]

private theorem order_twenty_five_models (G : FiniteGrp.{0}) (hG : Nat.card G = 25) :
    Nonempty (G ≃* CyclicTwentyFive) ∨ Nonempty (G ≃* Plane) := by
  let A := FiniteGrp.of CyclicTwentyFive
  let B := FiniteGrp.of Plane
  have hA : Nat.card A = 25 := by
    change Nat.card CyclicTwentyFive = 25
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 25 := by
    change Nat.card Plane = 25
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  let : IsCyclic A := inferInstanceAs (IsCyclic CyclicTwentyFive)
  have hne : cls A ≠ cls B := by
    intro h
    obtain ⟨e⟩ := (cls_eq_iff A B).mp h
    have hexp : Monoid.exponent B = 5 := by
      change AddMonoid.exponent (ZMod 5 × ZMod 5) = 5
      simp [AddMonoid.exponent_prod]
    exact ((not_isCyclic_iff_exponent_eq_prime Nat.prime_five hB).mpr hexp) (e.isCyclic.mp inferInstance)
  have hsub : {cls A, cls B} ⊆ cls '' {H : FiniteGrp.{0} | Nat.card H = 25} := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨A, hA, rfl⟩
    · exact ⟨B, hB, rfl⟩
  have hmodels := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_pair hne]
    exact (g_prime_sq Nat.prime_five).le) (classes_finite 25)
  have hc : cls G ∈ ({cls A, cls B} : Set _) := hmodels ▸ ⟨G, hG, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  exact hc.imp ((cls_eq_iff G A).mp) ((cls_eq_iff G B).mp)

private abbrev SplitModels :=
  ((CyclicFour →* MulAut CyclicTwentyFive) ⊕ (KleinFour →* MulAut CyclicTwentyFive)) ⊕
    ((CyclicFour →* MulAut Plane) ⊕ (KleinFour →* MulAut Plane))

local instance hundredFiniteMulAut {A : Type} [Group A] [Finite A] : Finite (MulAut A) :=
  Finite.of_injective (fun e : MulAut A => (e : A → A)) DFunLike.coe_injective

local instance hundredFiniteMonoidHom {A B : Type} [Group A] [Group B] [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

local instance hundredFiniteSemidirectProduct {A B : Type} [Group A] [Group B] [Finite A] [Finite B] (φ : B →* MulAut A) :
    Finite (A ⋊[φ] B) := Finite.of_equiv (A × B) SemidirectProduct.equivProd.symm

private def splitModel : SplitModels → FiniteGrp.{0}
  | .inl (.inl φ) => FiniteGrp.of (CyclicTwentyFive ⋊[φ] CyclicFour)
  | .inl (.inr φ) => FiniteGrp.of (CyclicTwentyFive ⋊[φ] KleinFour)
  | .inr (.inl φ) => FiniteGrp.of (Plane ⋊[φ] CyclicFour)
  | .inr (.inr φ) => FiniteGrp.of (Plane ⋊[φ] KleinFour)

private theorem order_hundred_models (G : FiniteGrp.{0}) (hG : Nat.card G = 100) :
    ∃ i, Nonempty (G ≃* splitModel i) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 4) hG (by decide)
  have hcount : Nat.card (Sylow 5 G) = 1 := by
    have hd := Nat.le_of_dvd (by decide : 0 < 4) (hindex ▸ P.card_dvd_index)
    have hm := card_sylow_modEq_one 5 G
    change Nat.card (Sylow 5 G) % 5 = 1 % 5 at hm
    omega
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  let : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hcop : (Nat.card P).Coprime P.index := by rw [hP, hindex]; decide +kernel
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQcard : Nat.card Q = 4 := hQ.symm.index_eq_card.symm.trans hindex
  let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
  rcases order_twenty_five_models (FiniteGrp.of P) hP with hu | hu <;>
    rcases hu with ⟨u⟩ <;> rcases order_four_models Q hQcard with hv | hv <;> rcases hv with ⟨v⟩
  · exact ⟨.inl (.inl _), ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩
  · exact ⟨.inl (.inr _), ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩
  · exact ⟨.inr (.inl _), ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩
  · exact ⟨.inr (.inr _), ⟨e.trans (SemidirectProduct.congr' u v)⟩⟩

private theorem order_hundred_bound_of_actions
    (hplane : Nat.card (CyclicFour →* MulAut Plane) ≤ 184)
    (rep : Fin 96 → (KleinFour →* MulAut Plane))
    (hrep : ∀ φ : KleinFour →* MulAut Plane, ∃ i,
      Nonempty ((Plane ⋊[φ] KleinFour) ≃* (Plane ⋊[rep i] KleinFour))) :
    g 100 ≤ 300 := by
  let Models :=
    ((CyclicFour →* MulAut CyclicTwentyFive) ⊕ (KleinFour →* MulAut CyclicTwentyFive)) ⊕
      ((CyclicFour →* MulAut Plane) ⊕ Fin 96)
  let f : Models → SplitModels := Sum.map id (Sum.map id rep)
  let model := splitModel ∘ f
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 100} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := order_hundred_models G hG
    rcases i with ((φ | φ) | (φ | φ))
    · exact ⟨.inl (.inl φ), ((cls_eq_iff G _).mpr ⟨e⟩).symm⟩
    · exact ⟨.inl (.inr φ), ((cls_eq_iff G _).mpr ⟨e⟩).symm⟩
    · exact ⟨.inr (.inl φ), ((cls_eq_iff G _).mpr ⟨e⟩).symm⟩
    · obtain ⟨j, ⟨u⟩⟩ := hrep φ
      let j' : Models := .inr (.inr j)
      refine ⟨j', ((cls_eq_iff G (model j')).mpr ⟨?_⟩).symm⟩
      exact e.trans u
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 100}).ncard ≤ 300
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card Models := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 300 := by
      rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_fin]
      have h₁ := card_cyclic_four_cyclic_twenty_five_actions_le
      have h₂ := card_klein_four_cyclic_twenty_five_actions_le
      omega

/-- At most three hundred isomorphism classes have order one hundred. -/
theorem g_hundred_le_three_hundred : g 100 ≤ 300 := by
  obtain ⟨rep, hrep⟩ := exists_representatives_plane_five_klein_actions
  exact order_hundred_bound_of_actions card_cyclic_four_elementary_five_actions_le rep hrep

end Erdos1160

/-- info: 'Erdos1160.g_hundred_le_three_hundred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_hundred_le_three_hundred
