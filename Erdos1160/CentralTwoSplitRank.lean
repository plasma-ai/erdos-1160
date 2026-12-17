module

public import Erdos1160.CentralTwoForwardCover
public import Erdos1160.FrattiniCoordinates

/-!
# The generator rank of a split central extension

Adding a direct factor of order two increases the generator rank of a
finite 2-group. This excludes the zero factor set from a rank-preserving
extension cover.
-/

@[expose] public section

namespace Erdos1160

/-- A new elementary abelian direct factor contributes at least one to the
rank of a finite 2-group. -/
theorem rank_add_one_le_rank_prod_centralTwo {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) : Group.rank Q + 1 ≤ Group.rank (Q × CentralTwo) := by
  let d := Group.rank Q
  let V := Fin d → ZMod 2
  let append : (V × ZMod 2) ≃+ (Fin (d + 1) → ZMod 2) :=
    { toFun := fun x => Fin.lastCases (motive := fun _ => ZMod 2) x.2 x.1
      invFun := fun y => (fun i => y i.castSucc, y (Fin.last d))
      left_inv := fun x => Prod.ext (by
        funext i
        simp) (by simp)
      right_inv := fun y => funext fun i => by
        refine Fin.lastCases ?_ ?_ i
        · exact Fin.lastCases_last
        · exact fun j => Fin.lastCases_castSucc j
      map_add' := fun x y => funext fun i => by
        refine Fin.lastCases ?_ ?_ i <;> simp
        intro j
        rfl }
  let e : Multiplicative V × CentralTwo ≃* Multiplicative (Fin (d + 1) → ZMod 2) :=
    (MulEquiv.prodMultiplicative (G := V) (H := ZMod 2)).symm.trans append.toMultiplicative
  obtain ⟨q⟩ := frattini_binary_coordinates hQ
  let f : Q →* Multiplicative V := q.toMonoidHom.comp (QuotientGroup.mk' (frattini Q))
  have hf : Function.Surjective f := q.surjective.comp (QuotientGroup.mk'_surjective _)
  let p := f.prodMap (MonoidHom.id CentralTwo)
  have hp : Function.Surjective p := by
    rintro ⟨x, y⟩
    obtain ⟨z, hz⟩ := hf x
    exact ⟨(z, y), Prod.ext hz rfl⟩
  have h := Group.rank_le_of_surjective (e.toMonoidHom.comp p) (e.surjective.comp hp)
  simpa only [rank_binary_coordinates, d] using h

/-- The zero binary factor set has rank at least one greater than its quotient. -/
theorem centralTwoModel_rank_zero_ge {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (hzero : IsCentralTwoCocycle (0 : Q → Q → ZMod 2)) :
    Group.rank Q + 1 ≤ Group.rank (centralTwoModel 0 hzero) := by
  let e : centralTwoModel 0 hzero ≃* Q × CentralTwo :=
    { toEquiv := Equiv.prodCongr (Equiv.refl Q) Multiplicative.ofAdd
      map_mul' := fun x y => Prod.ext rfl (by
        change x.2 + y.2 + 0 = x.2 + y.2
        exact add_zero _) }
  rw [Group.rank_congr e]
  exact rank_add_one_le_rank_prod_centralTwo hQ

end Erdos1160

/-- info: 'Erdos1160.centralTwoModel_rank_zero_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.centralTwoModel_rank_zero_ge
