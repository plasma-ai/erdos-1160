module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The tables whose rows at the specified pivots are the standard basis vectors. -/
abbrev BinaryPivotTables {I : Type*} {m : ℕ} (piv : Fin m ↪ I) :=
  {b : I → Fin m → 𝔽₂ // ∀ i, b (piv i) = Pi.single i 1}

/-- Each prescribed pivot removes one row of freely chosen coefficients. -/
theorem card_binary_pivot_tables_le {I : Type*} [Finite I] {m : ℕ} (piv : Fin m ↪ I) :
    Nat.card (BinaryPivotTables piv) ≤ 2 ^ (m * (Nat.card I - m)) := by
  classical
  let J := {i : I // i ∉ Set.range piv}
  let f : BinaryPivotTables piv → (J → Fin m → 𝔽₂) := fun b i => b.val i
  have hf : Function.Injective f := by
    intro b c h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Set.range piv
    · obtain ⟨j, rfl⟩ := hi
      rw [b.property j, c.property j]
    · exact congrFun h ⟨i, hi⟩
  have hcard : Nat.card J = Nat.card I - m := by
    have hsum := Nat.card_congr (Equiv.sumCompl (fun i : I => i ∈ Set.range piv))
    change Nat.card ((Set.range piv) ⊕ J) = Nat.card I at hsum
    rw [Nat.card_sum, Nat.card_range_of_injective piv.injective, Nat.card_fin] at hsum
    omega
  calc
    Nat.card (BinaryPivotTables piv) ≤ Nat.card (J → Fin m → 𝔽₂) :=
      Nat.card_le_card_of_injective f hf
    _ = 2 ^ (m * (Nat.card I - m)) := by
      rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul, hcard]

/-- The number of tail tables with standard basis rows at some ordered pivots. -/
theorem card_binary_pivot_tables_exists_le {I : Type*} [Finite I] {m : ℕ} :
    Nat.card {b : I → Fin m → 𝔽₂ // ∃ piv : Fin m ↪ I, ∀ i, b (piv i) = Pi.single i 1} ≤
      (Nat.card I) ^ m * 2 ^ (m * (Nat.card I - m)) := by
  classical
  let A := {b : I → Fin m → 𝔽₂ // ∃ piv : Fin m ↪ I, ∀ i, b (piv i) = Pi.single i 1}
  let f : (Σ piv : Fin m ↪ I, BinaryPivotTables piv) → A :=
    fun a => ⟨a.2.val, ⟨a.1, a.2.property⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨b, piv, h⟩
    exact ⟨⟨piv, ⟨b, h⟩⟩, rfl⟩
  let := Fintype.ofFinite (Fin m ↪ I)
  have hp : Nat.card (Fin m ↪ I) ≤ (Nat.card I) ^ m := by
    calc
      Nat.card (Fin m ↪ I) ≤ Nat.card (Fin m → I) :=
        Nat.card_le_card_of_injective (fun e : Fin m ↪ I => (e : Fin m → I)) DFunLike.coe_injective
      _ = (Nat.card I) ^ m := by rw [Nat.card_fun, Nat.card_fin]
  calc
    Nat.card A ≤ Nat.card (Σ piv : Fin m ↪ I, BinaryPivotTables piv) :=
      Nat.card_le_card_of_surjective f hf
    _ ≤ Nat.card (Fin m ↪ I) * 2 ^ (m * (Nat.card I - m)) := by
      rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := Fin m ↪ I)]
      calc
        ∑ p : Fin m ↪ I, Nat.card (BinaryPivotTables p) ≤
            ∑ _p : Fin m ↪ I, 2 ^ (m * (Nat.card I - m)) :=
          Finset.sum_le_sum fun p _ => card_binary_pivot_tables_le p
        _ = _ := by simp
    _ ≤ (Nat.card I) ^ m * 2 ^ (m * (Nat.card I - m)) := Nat.mul_le_mul_right _ hp

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_binary_pivot_tables_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_binary_pivot_tables_le

/-- info: 'Erdos1160.Higman.card_binary_pivot_tables_exists_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_binary_pivot_tables_exists_le
