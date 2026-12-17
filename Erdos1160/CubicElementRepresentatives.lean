module

public import Mathlib.GroupTheory.Sylow

/-!
# Conjugacy representatives for cube roots of the identity

When nine does not divide the group order, every nonidentity cube root of
the identity generates a Sylow three subgroup. A chosen generator and its
powers cover all such elements up to conjugacy.
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

private theorem exists_sylow_three_eq_zpowers {A : Type*} [Group A] [Finite A]
    (hA : ¬ 9 ∣ Nat.card A) {x : A} (hx : orderOf x = 3) :
    ∃ S : Sylow 3 A, (S : Subgroup A) = Subgroup.zpowers x := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card (Subgroup.zpowers x) = 3 := (Nat.card_zpowers x).trans hx
  have hp : IsPGroup 3 (Subgroup.zpowers x) := IsPGroup.of_card (n := 1) (by simpa using hcard)
  obtain ⟨S, hS⟩ := hp.exists_le_sylow
  obtain ⟨n, hn⟩ := S.isPGroup'.exists_card_eq
  have hle : n ≤ 1 := by
    by_contra! h
    have hdvd := S.toSubgroup.card_subgroup_dvd_card
    rw [show Nat.card S.toSubgroup = 3 ^ n from hn] at hdvd
    exact hA ((pow_dvd_pow 3 (by omega : 2 ≤ n)).trans hdvd)
  have hsize : Nat.card S.toSubgroup ≤ Nat.card (Subgroup.zpowers x) := by
    rw [show Nat.card S.toSubgroup = 3 ^ n from hn, hcard]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hle
  exact ⟨S, (Subgroup.eq_of_le_of_card_ge hS hsize).symm⟩

/-- At most three elements cover all cube roots of the identity up to
conjugacy when nine does not divide the group order. -/
theorem exists_cubic_element_conjugacy_cover {A : Type*} [Group A] [Finite A]
    (hA : ¬ 9 ∣ Nat.card A) :
    ∃ rep : Fin 3 → A, ∀ x : A, x ^ 3 = 1 → ∃ i, ∃ e : A, MulAut.conj e x = rep i := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases h : ∃ x : A, x ^ 3 = 1 ∧ x ≠ 1
  · obtain ⟨y, hy, hyne⟩ := h
    let rep (i : Fin 3) := y ^ (i : ℕ)
    refine ⟨rep, fun x hx => ?_⟩
    by_cases hxe : x = 1
    · exact ⟨0, 1, by simp [rep, hxe]⟩
    have hxo : orderOf x = 3 := orderOf_eq_prime hx hxe
    have hyo : orderOf y = 3 := orderOf_eq_prime hy hyne
    obtain ⟨S, hS⟩ := exists_sylow_three_eq_zpowers hA hxo
    obtain ⟨T, hT⟩ := exists_sylow_three_eq_zpowers hA hyo
    obtain ⟨e, he⟩ := exists_smul_eq A S T
    have hxS : x ∈ (S : Subgroup A) := hS.symm ▸ Subgroup.mem_zpowers x
    have hxT : MulAut.conj e x ∈ Subgroup.zpowers y := by
      rw [← hT, ← he, Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj e) _ hxS
    have hf := mem_zpowers_iff_mem_range_orderOf.mp hxT
    rw [hyo] at hf
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp hf
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, e, hie.symm⟩
  · refine ⟨fun _ => 1, fun x hx => ⟨0, 1, ?_⟩⟩
    by_contra! hne
    exact h ⟨x, hx, by simpa using hne⟩

/-- info: 'Erdos1160.exists_cubic_element_conjugacy_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cubic_element_conjugacy_cover

end Erdos1160
