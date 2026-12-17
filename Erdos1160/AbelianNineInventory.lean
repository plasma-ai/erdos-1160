module

public import Erdos1160.NonabelianNineInventory

/-! # Order-nine subgroups when cubing is nontrivial -/

@[expose] public section

open Subgroup Finset

namespace Erdos1160.Order25920

variable {A : Type*} [Group A] [Finite A]

/-- Distinct cyclic order-nine subgroups have disjoint sets of six generators. -/
theorem cyclic_nine_subgroups_le (hA : Nat.card A = 81) :
    Nat.card {H : Subgroup A // Nat.card H = 9 ∧ IsCyclic H} ≤ 13 := by
  classical
  let S := {H : Subgroup A // Nat.card H = 9 ∧ IsCyclic H}
  let F (H : S) := {x : H.val // orderOf x = 9}
  let f (q : Σ H : S, F H) : A := q.2.val.val
  have recover (q : Σ H : S, F H) : zpowers (f q) = q.1.val := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr q.2.val.property)
    rw [Nat.card_zpowers,q.1.property.1]
    rw [orderOf_coe,q.2.property]
  have inj : Function.Injective f := by
    rintro ⟨H,x⟩ ⟨K,y⟩ he
    have h : H = K := Subtype.ext ((recover ⟨H,x⟩).symm.trans
      ((congrArg zpowers he).trans (recover ⟨K,y⟩)))
    subst K
    have hxy : x = y := Subtype.ext (Subtype.ext he)
    subst y
    rfl
  have six (H : S) : Nat.card (F H) = 6 := by
    let : IsCyclic H.val := H.property.2
    let := Fintype.ofFinite H.val
    have dvd : 9 ∣ Fintype.card H.val := by rw [← Nat.card_eq_fintype_card,H.property.1]
    change Nat.card {x : H.val // orderOf x = 9} = 6
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (IsCyclic.card_orderOf_eq_totient dvd).trans (by decide +kernel)
  let : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  let := Fintype.ofFinite S
  have cap := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sigma,hA] at cap
  simp only [six,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card] at cap
  change Nat.card S ≤ 13
  omega

/-- A noncyclic group of order nine has exponent three. -/
private theorem cube_of_noncyclic_nine (hA : Nat.card A = 9) (hc : ¬ IsCyclic A) (x : A) : x^3 = 1 := by
  have dvd := orderOf_dvd_natCard x
  rw [hA] at dvd
  have ne : orderOf x ≠ 9 := fun he => hc (isCyclic_of_orderOf_eq_card x (he.trans hA.symm))
  have cert : ∀ d ∈ (9 : ℕ).divisors, d ≠ 9 → d ∣ 3 := by decide +kernel
  exact orderOf_dvd_iff_pow_eq_one.mp (cert _ (Nat.mem_divisors.mpr ⟨dvd,by decide⟩) ne)

/-- A finite abelian group of order 81 in which some cube is nontrivial has
at most 13 cyclic and 15 noncyclic subgroups of order nine. -/
theorem abelian_order_nine_subgroups_le [IsMulCommutative A] (hA : Nat.card A = 81)
    (move : ∃ x : A, x ^ 3 ≠ 1) : Nat.card {H : Subgroup A // Nat.card H = 9} ≤ 28 := by
  classical
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := IsMulCommutative.is_comm.comm }
  let T := (powMonoidHom (α := A) 3).ker
  have proper : T ≠ ⊤ := by
    obtain ⟨x,hx⟩ := move
    exact fun eq => hx (show x ∈ T from eq ▸ mem_top x)
  have t := proper_order_eighty_one_subgroup_le hA proper
  let e : {q : A × A // q.1 ∈ T ∧ q.2 ∈ T} ≃ T × T :=
    { toFun := fun q => (⟨q.val.1,q.property.1⟩,⟨q.val.2,q.property.2⟩)
      invFun := fun q => ⟨(q.1.val,q.2.val),q.1.property,q.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cap := order_nine_subgroups_mul_48_le (A := A) (fun H => ¬IsCyclic H)
    (fun x y => x ∈ T ∧ y ∈ T) (fun H size hc x y => by
      refine ⟨?_,?_⟩
      · exact congrArg H.subtype (cube_of_noncyclic_nine size hc x)
      · exact congrArg H.subtype (cube_of_noncyclic_nine size hc y))
  rw [Nat.card_congr e,Nat.card_prod] at cap
  have ts := Nat.mul_le_mul t t
  let S := {H : Subgroup A | Nat.card H = 9 ∧ IsCyclic H}
  let U := {H : Subgroup A | Nat.card H = 9 ∧ ¬IsCyclic H}
  have hs : S.ncard ≤ 13 := cyclic_nine_subgroups_le hA
  have hu : U.ncard ≤ 15 := by change Nat.card {H : Subgroup A // Nat.card H = 9 ∧ ¬IsCyclic H} ≤ 15; omega
  have eq : {H : Subgroup A | Nat.card H = 9} = S ∪ U := by
    ext H
    change Nat.card H = 9 ↔ (_ ∧ IsCyclic H) ∨ (_ ∧ ¬IsCyclic H)
    tauto
  have all := Set.ncard_union_le S U
  rw [← eq] at all
  change {H : Subgroup A | Nat.card H = 9}.ncard ≤ 28
  omega

end Erdos1160.Order25920
