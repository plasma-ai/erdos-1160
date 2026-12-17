module

public import Erdos1160.TernarySylowTwoWreath
import Erdos1160.GeneralLinearGroupBlockDiagonal

/-!
# Square roots of the identity in ternary dimension at most five

A scalar block of size one doubles the Sylow two subgroup in dimension four.
Both possible scalar entries square to one, doubling the count of roots.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem card_ternary_units : Nat.card (ZMod 3)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

private theorem card_square_eq_one_ternary_units_prod (G : Type*) [Group G] :
    Nat.card {x : G × (ZMod 3)ˣ // x ^ 2 = 1} = Nat.card {x : G // x ^ 2 = 1} * 2 := by
  let e : {x : G × (ZMod 3)ˣ // x ^ 2 = 1} ≃ {x : G // x ^ 2 = 1} × (ZMod 3)ˣ :=
    { toFun := fun ⟨⟨g, u⟩, h⟩ => (⟨g, congrArg Prod.fst h⟩, u)
      invFun := fun ⟨g, u⟩ => ⟨(g.1, u), Prod.ext g.2 (ZMod.units_pow_card_sub_one_eq_one 3 u)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, card_ternary_units]

/-- A Sylow two subgroup in ternary dimension five has order 1024
and exactly 104 elements whose square is the identity. -/
theorem exists_sylow_two_ternary_five : ∃ P : Sylow 2 (GL (Fin 5) (ZMod 3)),
    Nat.card P = 1024 ∧ Nat.card {p : P // p ^ 2 = 1} = 104 := by
  obtain ⟨P, hP, hs⟩ := exists_sylow_two_ternary_four
  let Q := (P : Subgroup (GL (Fin 4) (ZMod 3)))
  let ι := Q.subtype.prodMap (MonoidHom.id (ZMod 3)ˣ)
  let f : P × (ZMod 3)ˣ →* GL (Fin 5) (ZMod 3) := (scalarBlockGeneralLinearGroup (ZMod 3) 4).comp ι
  have hι : Function.Injective ι := by
    intro x y h
    have h₁ := congrArg (fun v : GL (Fin 4) (ZMod 3) × (ZMod 3)ˣ => v.1) h
    have h₂ := congrArg (fun v : GL (Fin 4) (ZMod 3) × (ZMod 3)ˣ => v.2) h
    exact Prod.ext (Subtype.ext h₁) h₂
  have hf : Function.Injective f := (scalarBlockGeneralLinearGroup_injective (ZMod 3) 4).comp hι
  let S := f.range
  let e : P × (ZMod 3)ˣ ≃* S := MonoidHom.ofInjective hf
  have hcard : Nat.card S = 1024 := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, hP, card_ternary_units]
  have hsq : Nat.card {x : S // x ^ 2 = 1} = 104 := calc
    _ = Nat.card {x : P × (ZMod 3)ˣ // x ^ 2 = 1} := (card_square_eq_one_congr e).symm
    _ = Nat.card {x : P // x ^ 2 = 1} * 2 := card_square_eq_one_ternary_units_prod P
    _ = 104 := by rw [hs]
  have hL : Nat.card (GL (Fin 5) (ZMod 3)) = 475566474240 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 5).trans (by decide +kernel)
  have hindex : S.index = 464420385 := by
    have h := S.card_mul_index
    rw [hcard, hL] at h
    omega
  let hS : IsPGroup 2 S := IsPGroup.of_card (n := 10) hcard
  exact ⟨hS.toSylow (by rw [hindex]; decide), hcard, hsq⟩

/-- In ternary dimension at most five, a Sylow two subgroup has at most 104
elements whose square is the identity. -/
theorem card_sylow_two_ternary_sq_eq_one_le_of_dim_le_five {d : ℕ} (hd : d ≤ 5)
    (P : Sylow 2 (GL (Fin d) (ZMod 3))) : Nat.card {p : P // p ^ 2 = 1} ≤ 104 := by
  by_cases h : d ≤ 4
  · exact (card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four h P).trans (by decide)
  have h5 : d = 5 := by omega
  subst d
  obtain ⟨Q, _, hQ⟩ := exists_sylow_two_ternary_five
  exact ((card_square_eq_one_congr (P.equiv Q)).trans hQ).le

/-- info: 'Erdos1160.exists_sylow_two_ternary_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sylow_two_ternary_five

/--
info: 'Erdos1160.card_sylow_two_ternary_sq_eq_one_le_of_dim_le_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_two_ternary_sq_eq_one_le_of_dim_le_five

end Erdos1160
