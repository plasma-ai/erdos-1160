module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.SylowCore
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow

/-!
# Semidirect products of order fifty-four

The Sylow three subgroup is normal because it has index two. The Sylow
two subgroup gives a complement, so the group comes from an order-two action.
-/

@[expose] public section

namespace Erdos1160

/-- Every group of order fifty-four is a semidirect product of its Sylow subgroups. -/
theorem order_fifty_four_split (G : Type) [Group G] [Finite G] (hG : Nat.card G = 54) :
    ∃ A : FiniteGrp.{0}, Nat.card A = 27 ∧
      ∃ φ : Multiplicative (ZMod 2) →* MulAut A,
        Nonempty (G ≃* A ⋊[φ] Multiplicative (ZMod 2)) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  let Q : Sylow 2 G := Classical.choice inferInstance
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul
    (a := 3) (k := 2) P hG (by decide)
  have hQ : Nat.card Q = 2 := by
    rw [Q.card_eq_multiplicity, hG]
    decide +kernel
  let : (P : Subgroup G).Normal := Subgroup.normal_of_index_eq_two hindex
  have hc : (P : Subgroup G).IsComplement' (Q : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hP, hQ, hG]; decide) (by rw [hP, hQ]; decide)
  have hTwo : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let eQ := mulEquivOfPrimeCardEq hQ hTwo
  let e := (SemidirectProduct.mulEquivSubgroup hc).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl P) eQ)
  exact ⟨FiniteGrp.of P, hP, _, ⟨e⟩⟩

/-- Two finite families covering the abelian-kernel and nonabelian-kernel semidirect
products give an upper bound for the number of groups of order fifty-four. -/
theorem g_fifty_four_le_of_models {ι κ : Type} [Finite ι] [Finite κ]
    (abelianModel : ι → FiniteGrp.{0}) (nonabelianModel : κ → FiniteGrp.{0})
    (hAbelian : ∀ (A : FiniteGrp.{0}), Nat.card A = 27 → IsAbelian A →
      ∀ φ : Multiplicative (ZMod 2) →* MulAut A, ∃ i,
        Nonempty ((A ⋊[φ] Multiplicative (ZMod 2)) ≃* abelianModel i))
    (hNonabelian : ∀ (A : FiniteGrp.{0}), Nat.card A = 27 → ¬ IsAbelian A →
      ∀ φ : Multiplicative (ZMod 2) →* MulAut A, ∃ i,
        Nonempty ((A ⋊[φ] Multiplicative (ZMod 2)) ≃* nonabelianModel i)) :
    g 54 ≤ Nat.card ι + Nat.card κ := by
  classical
  let model : ι ⊕ κ → FiniteGrp.{0} := Sum.elim abelianModel nonabelianModel
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 54} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨A, hA, φ, ⟨e⟩⟩ := order_fifty_four_split G hG
    by_cases hcomm : IsAbelian A
    · obtain ⟨i, ⟨f⟩⟩ := hAbelian A hA hcomm φ
      exact ⟨Sum.inl i, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩
    · obtain ⟨i, ⟨f⟩⟩ := hNonabelian A hA hcomm φ
      exact ⟨Sum.inr i, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 54}).ncard ≤ Nat.card ι + Nat.card κ
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (ι ⊕ κ) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = Nat.card ι + Nat.card κ := Nat.card_sum

end Erdos1160
