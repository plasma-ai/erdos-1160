module

public import Erdos1160.Classes

/-!
# Small values of `g`

These values show that the definition of `g` is not vacuous: there are no
groups of order zero, one group of each prime order, and at least two groups
of order four. Together they prove the pointwise comparison for `m ≤ 2`
without any hypothesis.

`g_zero` and its proof are adapted from `formal-conjectures`
(`FormalConjectures/ErdosProblems/1160.lean` at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Copyright 2026 The Formal
Conjectures Authors, under the Apache License 2.0).
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- There are no groups of order `0`. -/
theorem g_zero : g 0 = 0 := by
  have h : {G : FiniteGrp.{0} | Nat.card G = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun G hG => Nat.card_pos.ne' hG
  simp [g, h]

/-- If every group of order `n` is isomorphic to `K`, and `K` has order `n`, then `g n = 1`. -/
theorem g_eq_one_of_forall {n : ℕ} (K : FiniteGrp.{0}) (hK : Nat.card K = n)
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = n → Nonempty (G ≃* K)) : g n = 1 := by
  rw [g, Set.ncard_eq_one]
  refine ⟨cls K, Set.eq_singleton_iff_unique_mem.2 ⟨⟨K, hK, rfl⟩, ?_⟩⟩
  rintro _ ⟨G, hG, rfl⟩
  exact (cls_eq_iff G K).2 (h G hG)

/-- There is exactly one group of order `1`. -/
theorem g_one : g 1 = 1 := by
  have : Unique (FiniteGrp.of PUnit.{1}) := inferInstanceAs (Unique PUnit.{1})
  have hK : Nat.card (FiniteGrp.of PUnit.{1}) = 1 := Nat.card_unique
  refine g_eq_one_of_forall (FiniteGrp.of PUnit.{1}) hK fun G hG => ?_
  have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 hG).1
  have : Unique G := uniqueOfSubsingleton 1
  exact ⟨MulEquiv.ofUnique⟩

/-- There is exactly one group of each prime order. -/
theorem g_prime {p : ℕ} (hp : p.Prime) : g p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Multiplicative (ZMod p)) := inferInstanceAs (Finite (ZMod p))
  have hK : Nat.card (FiniteGrp.of (Multiplicative (ZMod p))) = p := by
    show Nat.card (Multiplicative (ZMod p)) = p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact g_eq_one_of_forall _ hK fun G hG => ⟨mulEquivOfPrimeCardEq hG hK⟩

/-- The cyclic group of order four and the Klein four-group are not isomorphic,
so there are at least two groups of order `4`. -/
theorem two_le_g_four : 2 ≤ g 4 := by
  have : Finite (Multiplicative (ZMod 4)) := inferInstanceAs (Finite (ZMod 4))
  have : Finite (Multiplicative (ZMod 2 × ZMod 2)) := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
  let Z4 := FiniteGrp.of (Multiplicative (ZMod 4))
  let V4 := FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2))
  have h4 : Nat.card Z4 = 4 := by
    show Nat.card (Multiplicative (ZMod 4)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hV : Nat.card V4 = 4 := by
    show Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hne : cls Z4 ≠ cls V4 := by
    rw [Ne, cls_eq_iff]
    rintro ⟨e⟩
    have hsq : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
    let a : Z4 := Multiplicative.ofAdd (1 : ZMod 4)
    have he : e (a * a) = e 1 := by
      rw [map_mul, map_one]
      exact hsq (Multiplicative.toAdd (e a : Multiplicative (ZMod 2 × ZMod 2)))
    have hx : (1 : ZMod 4) + 1 = 0 :=
      congrArg (Multiplicative.toAdd : Multiplicative (ZMod 4) → ZMod 4) (e.injective he)
    exact absurd hx (by decide)
  rw [g, Nat.two_le_iff, Ne, Set.ncard_eq_zero (classes_finite 4), Ne,
    Set.ncard_eq_one]
  refine ⟨Set.Nonempty.ne_empty ⟨_, Z4, h4, rfl⟩, ?_⟩
  rintro ⟨a, ha⟩
  have hZ : cls Z4 ∈ cls '' {G : FiniteGrp.{0} | Nat.card G = 4} := ⟨Z4, h4, rfl⟩
  have hV' : cls V4 ∈ cls '' {G : FiniteGrp.{0} | Nat.card G = 4} := ⟨V4, hV, rfl⟩
  rw [ha, Set.mem_singleton_iff] at hZ hV'
  exact hne (hZ.trans hV'.symm)

/-- Without any hypothesis, the pointwise comparison holds for `m ≤ 2`. -/
theorem pointwise_le_two {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 2) :
    g n ≤ g (2 ^ m) := by
  have hn3 : n ≤ 3 ∨ n = 4 := by
    have : 2 ^ m ≤ 4 := by
      calc 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hm
        _ = 4 := by norm_num
    omega
  rcases hn3 with hn3 | rfl
  · have hg : g n = 1 := by
      interval_cases n
      · exact g_one
      · exact g_prime Nat.prime_two
      · exact g_prime Nat.prime_three
    rw [hg]
    exact one_le_g (by positivity)
  · have hm2 : m = 2 := by
      by_contra h
      interval_cases m <;> simp_all
    rw [hm2]
    rfl

end Erdos1160
