module

public import Erdos1160.External.Burnside.ClassSum

/-! # A centralizer bound from the square of a conjugacy class -/

@[expose] public section

namespace Erdos1160

theorem class_square_coefficient_mul_card_le {G : Type*} [Group G] [Fintype G]
    (c e : ConjClasses G) :
    MonoidAlgebra.classMulCoeff G c c e * Nat.card e.carrier ≤ Nat.card c.carrier ^ 2 := by
  classical
  let F (z : e.carrier) := {p : G × G // p.1 ∈ c.carrier ∧ p.2 ∈ c.carrier ∧ p.1 * p.2 = z.val}
  let g (a : Σ z : e.carrier, F z) : c.carrier × c.carrier :=
    (⟨a.2.val.1, a.2.property.1⟩, ⟨a.2.val.2, a.2.property.2.1⟩)
  have hg : Function.Injective g := by
    rintro ⟨⟨z, hz⟩, ⟨⟨u, v⟩, hu, hv, hzuv⟩⟩ ⟨⟨z', hz'⟩, ⟨⟨u', v'⟩, hu', hv', hzuv'⟩⟩ h
    have ha : u = u' := congrArg (fun b : c.carrier × c.carrier => b.1.val) h
    have hb : v = v' := congrArg (fun b : c.carrier × c.carrier => b.2.val) h
    subst u'; subst v'
    change u * v = z at hzuv
    change u * v = z' at hzuv'
    subst z; subst z'; rfl
  have h := Nat.card_le_card_of_injective g hg
  have he (z : e.carrier) : Nat.card (F z) = MonoidAlgebra.classMulCoeff G c c e :=
    (MonoidAlgebra.classMulCoeff_eq z.property).symm
  rwa [Nat.card_prod, ← pow_two, Nat.card_sigma, Finset.sum_congr rfl (fun z _ => he z),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, Nat.mul_comm] at h

theorem centralizer_sq_le_of_class_mul_coeff {G : Type*} [Group G] [Fintype G] (x t : G)
    (hk : MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t) (ConjClasses.mk x) =
      Nat.card (Subgroup.centralizer ({x} : Set G))) :
    Nat.card (Subgroup.centralizer ({t} : Set G)) ^ 2 ≤ Nat.card G := by
  have h := class_square_coefficient_mul_card_le (ConjClasses.mk t) (ConjClasses.mk x)
  rw [hk, Nat.mul_comm, ConjClasses.nat_card_carrier_mul_card_centralizer] at h
  let a := Nat.card (ConjClasses.mk t).carrier
  let b := Nat.card (Subgroup.centralizer ({t} : Set G))
  have hab : a * b = Nat.card G := ConjClasses.nat_card_carrier_mul_card_centralizer t
  change Nat.card G ≤ a ^ 2 at h
  rw [← hab, pow_two] at h
  let : Nonempty (ConjClasses.mk t).carrier := ⟨⟨t, ConjClasses.mem_carrier_mk⟩⟩
  have ha : 0 < a := Nat.card_pos
  have hba : b ≤ a := Nat.le_of_mul_le_mul_left h ha
  change b ^ 2 ≤ Nat.card G
  rw [pow_two, ← hab]
  exact Nat.mul_le_mul_right _ hba

end Erdos1160
