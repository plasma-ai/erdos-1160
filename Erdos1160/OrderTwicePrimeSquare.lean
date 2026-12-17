module

public import Erdos1160.PrimeSquareAndFifteen
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.CyclicPrimePowerAction
import Erdos1160.ElementaryTwoActions
import Erdos1160.SylowCore
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Groups of order twice an odd prime square

The Sylow subgroup of index two is normal and has a complement. The
prime-square classification reduces the count to actions on the cyclic
and elementary abelian groups.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private abbrev Two := Multiplicative (ZMod 2)
private abbrev CyclicSquare (p : ℕ) := Multiplicative (ZMod (p ^ 2))
private abbrev ElementarySquare (p : ℕ) := Multiplicative (ZMod p × ZMod p)

private theorem order_prime_square_models {p : ℕ} (hp : p.Prime)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* CyclicSquare p) ∨ Nonempty (G ≃* ElementarySquare p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A := FiniteGrp.of (CyclicSquare p)
  let B := FiniteGrp.of (ElementarySquare p)
  have hA : Nat.card A = p ^ 2 := by
    change Nat.card (CyclicSquare p) = p ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = p ^ 2 := by
    change Nat.card (ElementarySquare p) = p ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, pow_two]
  let : IsCyclic A := inferInstanceAs (IsCyclic (CyclicSquare p))
  have hne : cls A ≠ cls B := by
    intro he
    obtain ⟨e⟩ := (cls_eq_iff A B).mp he
    have hExp : Monoid.exponent B = p := by
      change AddMonoid.exponent (ZMod p × ZMod p) = p
      simp [AddMonoid.exponent_prod]
    exact ((not_isCyclic_iff_exponent_eq_prime hp hB).mpr hExp) (e.isCyclic.mp inferInstance)
  have hsub : {cls A, cls B} ⊆ cls '' {H : FiniteGrp.{0} | Nat.card H = p ^ 2} := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨A, hA, rfl⟩
    · exact ⟨B, hB, rfl⟩
  have hmodels := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_pair hne]
    exact (g_prime_sq hp).le) (classes_finite (p ^ 2))
  have hc : cls G ∈ ({cls A, cls B} : Set _) := hmodels ▸ ⟨G, hG, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  exact hc.imp ((cls_eq_iff G A).mp) ((cls_eq_iff G B).mp)

private theorem order_twice_prime_square_models {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (G : Type) [Group G] [Finite G] (hG : Nat.card G = 2 * p ^ 2) :
    (∃ φ : Two →* MulAut (CyclicSquare p), Nonempty (G ≃* (CyclicSquare p) ⋊[φ] Two)) ∨
    (∃ φ : Two →* MulAut (ElementarySquare p),
      Nonempty (G ≃* (ElementarySquare p) ⋊[φ] Two)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow p G := Classical.choice inferInstance
  have hpndvd : ¬ p ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hge := hp.two_le
    omega
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (hG.trans (Nat.mul_comm _ _)) hpndvd
  let : (P : Subgroup G).Normal := Subgroup.normal_of_index_eq_two hindex
  have hcop : Nat.Coprime (Nat.card P) P.index := by
    rw [hP, hindex]
    exact (hp.coprime_iff_not_dvd.mpr hpndvd).pow_left 2
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQcard : Nat.card Q = 2 := hQ.symm.index_eq_card.symm.trans hindex
  have hTwo : Nat.card Two = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let eQ := mulEquivOfPrimeCardEq hQcard hTwo
  let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
  rcases order_prime_square_models hp (FiniteGrp.of P) hP with h | h
  · obtain ⟨eP⟩ := h
    exact Or.inl ⟨_, ⟨e.trans (SemidirectProduct.congr' eP eQ)⟩⟩
  · obtain ⟨eP⟩ := h
    exact Or.inr ⟨_, ⟨e.trans (SemidirectProduct.congr' eP eQ)⟩⟩

/-- At most five isomorphism classes have order twice the square of an
odd prime. The cyclic kernel has two actions and the elementary abelian
kernel has three actions up to conjugacy. -/
theorem g_twice_prime_sq_le_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    g (2 * p ^ 2) ≤ 5 := by
  let : Fact p.Prime := ⟨hp⟩
  have hTwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ (2 : ℕ) := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hge := hp.two_le
    omega
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let (D : Type) [Group D] [Finite D] : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] : Finite (Two →* MulAut D) := Finite.of_injective
    (fun φ : Two →* MulAut D => (φ : Two → MulAut D)) DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] (φ : Two →* MulAut D) : Finite (D ⋊[φ] Two) :=
    Finite.of_equiv (D × Two) SemidirectProduct.equivProd.symm
  obtain ⟨rep, hrep⟩ := exists_representatives_plane_two_actions hTwo
  let M := (Two →* MulAut (CyclicSquare p)) ⊕ Fin 3
  let model : M → FiniteGrp.{0}
    | Sum.inl φ => FiniteGrp.of ((CyclicSquare p) ⋊[φ] Two)
    | Sum.inr i => FiniteGrp.of ((ElementarySquare p) ⋊[rep i] Two)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 2 * p ^ 2} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_twice_prime_square_models hp hp2 G hG with ⟨φ, h⟩ | ⟨φ, h⟩
    · exact ⟨Sum.inl φ, (cls_eq_iff G _).mpr h |>.symm⟩
    · obtain ⟨i, ⟨e⟩⟩ := hrep φ
      obtain ⟨f⟩ := h
      exact ⟨Sum.inr i, ((cls_eq_iff G _).mpr ⟨f.trans e⟩).symm⟩
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 * p ^ 2}).ncard ≤ 5
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card M := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ 5 := by
      rw [Nat.card_sum, Nat.card_fin]
      exact Nat.add_le_add_right (card_cyclic_prime_pow_actions_le hp hp2 (by decide : 0 < 2)) 3

/-- info: 'Erdos1160.g_twice_prime_sq_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_twice_prime_sq_le_five


/-- At most five isomorphism classes of groups have order eighteen. -/
theorem g_eighteen_le_five : g 18 ≤ 5 :=
  g_twice_prime_sq_le_five Nat.prime_three (by decide)

/-- At most five isomorphism classes of groups have order fifty. -/
theorem g_fifty_le_five : g 50 ≤ 5 :=
  g_twice_prime_sq_le_five (p := 5) Nat.prime_five (by decide)

end Erdos1160
