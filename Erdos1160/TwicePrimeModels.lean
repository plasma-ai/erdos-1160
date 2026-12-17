module

public import Erdos1160.PrimeTimesSmaller
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private theorem order_twice_prime_models_bundled {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 2 * p) :
    Nonempty (G ≃* Multiplicative (ZMod (2 * p))) ∨ Nonempty (G ≃* DihedralGroup p) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (2 * p) := ⟨Nat.mul_ne_zero two_ne_zero hp.ne_zero⟩
  let A := FiniteGrp.of (Multiplicative (ZMod (2 * p)))
  let B := FiniteGrp.of (DihedralGroup p)
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod (2 * p))))
  have hA : Nat.card A = 2 * p := by
    change Nat.card (Multiplicative (ZMod (2 * p))) = 2 * p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 2 * p := DihedralGroup.nat_card
  have hne : cls A ≠ cls B := by
    intro h
    obtain ⟨e⟩ := (cls_eq_iff A B).mp h
    exact DihedralGroup.not_isCyclic (by omega) (isCyclic_of_surjective e e.surjective)
  have hsub : ({cls A, cls B} : Set _) ⊆ cls '' {H : FiniteGrp.{0} | Nat.card H = 2 * p} := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨A, hA, rfl⟩
    · exact ⟨B, hB, rfl⟩
  have hmodels := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_pair hne]
    exact g_twice_prime_le_two hp hp2) (classes_finite (2 * p))
  have hc : cls G ∈ ({cls A, cls B} : Set _) := hmodels ▸ ⟨G, hG, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  exact hc.imp ((cls_eq_iff G A).mp) ((cls_eq_iff G B).mp)

/-- A group of order twice an odd prime is cyclic or dihedral. -/
theorem order_twice_prime_models {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 2 * p) :
    Nonempty (G ≃* Multiplicative (ZMod (2 * p))) ∨ Nonempty (G ≃* DihedralGroup p) := by
  classical
  let e : G ≃ Fin (2 * p) := (Finite.equivFin G).trans (finCongr hG)
  let inst : Group (Fin (2 * p)) := e.symm.group
  let K := @FiniteGrp.of (Fin (2 * p)) inst inferInstance
  let u : G ≃* K := @MulEquiv.symm (Fin (2 * p)) G e.symm.mul inferInstance e.symm.mulEquiv
  have hK : Nat.card K = 2 * p := Nat.card_fin _
  have hp' : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  rcases order_twice_prime_models_bundled hp hp' K hK with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl ⟨u.trans f⟩
  · exact Or.inr ⟨u.trans f⟩

/-- info: 'Erdos1160.order_twice_prime_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_twice_prime_models

end Erdos1160
