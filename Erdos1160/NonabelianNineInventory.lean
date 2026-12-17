module

public import Erdos1160.OrderNinePairBudget
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.PGroup

/-! # Order-nine subgroups in a nonabelian group of order 81 -/

@[expose] public section

open Subgroup Finset

namespace Erdos1160.Order25920

variable {A : Type*} [Group A] [Finite A]

theorem proper_order_eighty_one_subgroup_le (hA : Nat.card A = 81)
    {K : Subgroup A} (proper : K ≠ ⊤) : Nat.card K ≤ 27 := by
  have dvd := K.card_subgroup_dvd_card
  rw [hA] at dvd
  have hne : Nat.card K ≠ 81 := fun h => proper (K.eq_top_of_card_eq (h.trans hA.symm))
  have cert : ∀ n ∈ (81 : ℕ).divisors, n ≠ 81 → n ≤ 27 := by decide +kernel
  exact cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) hne

private theorem small_center (hA : Nat.card A = 81) (hn : ¬ IsMulCommutative A) :
    Nat.card (center A) ≤ 9 := by
  have bound := proper_order_eighty_one_subgroup_le hA (mt center_eq_top_iff.mp hn)
  have dvd := (center A).card_subgroup_dvd_card
  rw [hA] at dvd
  have hne : Nat.card (center A) ≠ 27 := by
    intro h
    have hq : Nat.card (A ⧸ center A) = 3 := by
      rw [← index_eq_card,index_eq_card_div,hA,h]
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : IsCyclic (A ⧸ center A) := isCyclic_of_prime_card hq
    exact hn (isMulCommutative_of_isCyclic_quotient_center_self A)
  have cert : ∀ n ∈ (81 : ℕ).divisors, n ≤ 27 → n ≠ 27 → n ≤ 9 := by decide +kernel
  exact cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) bound hne

/-- The centralizer of a noncentral element has at most 27 elements, and
the center has at most 9. Thus there are at most 2673 ordered commuting pairs. -/
theorem nonabelian_order_nine_subgroups_le (hA : Nat.card A = 81) (hn : ¬ IsMulCommutative A) :
    Nat.card {H : Subgroup A // Nat.card H = 9} ≤ 55 := by
  classical
  let := Fintype.ofFinite A
  let Z := center A
  let C (a : A) := centralizer ({a} : Set A)
  let e : {q : A × A // q.2 * q.1 = q.1 * q.2} ≃ Σ a : A, C a :=
    { toFun := fun q => ⟨q.val.1,⟨q.val.2,mem_centralizer_singleton_iff.mpr q.property⟩⟩
      invFun := fun q => ⟨(q.1,q.2.val),mem_centralizer_singleton_iff.mp q.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have localbound {a : A} (ha : a ∉ Z) : Nat.card (C a) ≤ 27 := by
    apply proper_order_eighty_one_subgroup_le hA
    exact fun eq => ha (centralizer_eq_top_iff_subset.mp eq (Set.mem_singleton a))
  have hc := Nat.card_congr e
  rw [Nat.card_sigma,← Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ Z)] at hc
  have cap₁ := Finset.sum_le_sum (s := Finset.univ) (fun (a : Z) _ =>
    show Nat.card (C a.val) ≤ 81 from (Nat.card_le_card_of_injective _ (C a.val).subtype_injective).trans hA.le)
  have cap₂ := Finset.sum_le_sum (s := Finset.univ) (fun (a : {a : A // a ∉ Z}) _ =>
    localbound a.property)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card] at cap₁ cap₂
  have partition := Set.ncard_add_ncard_compl (Z : Set A)
  change Nat.card Z + Nat.card {a : A // a ∉ Z} = Nat.card A at partition
  have zle : Nat.card Z ≤ 9 := small_center hA hn
  have cap := order_nine_subgroups_mul_48_le (A := A) (fun _ => True) (fun x y => y*x=x*y)
    (fun H hH _ x y => by
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      let : IsMulCommutative H := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hH
      exact congrArg Subtype.val (IsMulCommutative.is_comm.comm y x))
  simp only [and_true] at cap
  omega

end Erdos1160.Order25920
