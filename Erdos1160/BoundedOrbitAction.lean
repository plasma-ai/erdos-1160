module

public import Erdos1160.FixedPointFreeActionCodes

/-! # Counting labelled actions with an upper bound on the number of orbits -/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160.Order25920

variable {P X : Type} [Group P]

/-- At most k chosen points meet every orbit of a permutation representation. -/
def OrbitCover (a : P →* Perm X) (k : ℕ) : Prop :=
  ∃ s : Set X, s.ncard ≤ k ∧ ∀ x : X, ∃ y ∈ s, ∃ g : P, a g y = x

abbrev BoundedAction (P X : Type) [Group P] (k : ℕ) := {a : P →* Perm X // OrbitCover a k}

instance [Finite P] [Finite X] {k : ℕ} : Finite (BoundedAction P X k) :=
  Finite.of_injective (fun a : BoundedAction P X k => (a.val : P → Perm X))
    (fun _ _ he => Subtype.ext (DFunLike.coe_injective he))

theorem orbitCover_of_card_orbits [Finite X] [MulAction P X] {k : ℕ}
    (hc : Nat.card (orbitRel.Quotient P X) ≤ k) : OrbitCover (toPermHom P X) k := by
  let C := orbitRel.Quotient P X
  let s := Set.range (Quotient.out : C → X)
  have h : s.ncard ≤ Nat.card C := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
  refine ⟨s,h.trans hc,?_⟩
  intro x
  let c : C := Quotient.mk'' x
  refine ⟨c.out,⟨c,rfl⟩,?_⟩
  exact Quotient.exact' (Quotient.out_eq' c).symm

theorem orbitCover_of_card (a : P →* Perm X) : OrbitCover a (Nat.card X) :=
  ⟨Set.univ,Set.ncard_univ X ▸ le_rfl,fun x => ⟨x,Set.mem_univ x,1,by simp⟩⟩

/-- Restricting to the complement of one orbit removes at least one representative. -/
private theorem cover_complement [Finite X] {a : P →* Perm X} {k : ℕ} (cover : OrbitCover a (k+1))
    {U : Set X} (x : X) (hx : x ∈ U) (hU : ∀ (g : P) {y : X}, y ∈ U → a g y ∈ U)
    (b : P →* Perm (Uᶜ : Set X)) (hb : ∀ g (y : (Uᶜ : Set X)), (b g y).val = a g y.val) :
    OrbitCover b k := by
  classical
  obtain ⟨S,hS,hit⟩ := cover
  let T := {y : (Uᶜ : Set X) | y.val ∈ S}
  let j (y : T) : S := ⟨y.val.val,y.property⟩
  have ji : Function.Injective j := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : S => v.val) h))
  obtain ⟨z,hz,g,hgx⟩ := hit x
  have inU : z ∈ U := by
    have hg := hU g⁻¹ hx
    rw [← hgx,← Perm.mul_apply,← map_mul,inv_mul_cancel,map_one] at hg
    exact hg
  have miss : (⟨z,hz⟩ : S) ∉ Set.range j := by
    rintro ⟨y,eq⟩
    have he : y.val.val = z := congrArg Subtype.val eq
    exact y.val.property (he.symm ▸ inU)
  let := Fintype.ofFinite T
  let := Fintype.ofFinite S
  have lt := Fintype.card_lt_of_injective_of_notMem j ji miss
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card] at lt
  refine ⟨T,by change Nat.card T ≤ k; change Nat.card S ≤ k+1 at hS; omega,?_⟩
  intro w
  obtain ⟨z,hz,g,hg⟩ := hit w.val
  have out : z ∉ U := fun h => w.property (hg ▸ hU g h)
  exact ⟨⟨z,out⟩,hz,g,Subtype.ext ((hb g _).trans hg)⟩

end Erdos1160.Order25920
