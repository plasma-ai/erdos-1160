module

public import Erdos1160.FrattiniAutomorphism
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Centralizers in the Frattini action kernel

An automorphism commuting with the action is determined by its values on the
fixed generators and on one generator from each specified orbit. When its
Frattini action is trivial, each value differs from the original generator
by an element of the Frattini subgroup. The differences for fixed generators
are themselves fixed by the action.
-/

@[expose] public section

namespace Erdos1160

/-- Count automorphisms acting trivially on the Frattini quotient that commute
with an automorphism whose given orbits and fixed elements generate the group. -/
theorem card_frattini_kernel_centralizer_le_of_orbit_generators
    {G B I : Type*} [Group G] [Finite G] [Finite B] [Finite I]
    (α : MulAut G) (r : ℕ) (f : B → G) (u : I → G) (hf : ∀ i, α (f i) = f i)
    (hgen : Subgroup.closure (Set.range f ∪
      Set.range (fun i : Fin r × I => (α ^ (i.1 : ℕ)) (u i.2))) = ⊤) :
    Nat.card ((Subgroup.centralizer ({α} : Set (MulAut G))).subgroupOf
      (frattiniQuotientMulAut G).ker) ≤
      Nat.card {x : frattini G // α (x : G) = (x : G)} ^ Nat.card B *
        Nat.card (frattini G) ^ Nat.card I := by
  let H := (frattiniQuotientMulAut G).ker
  let K := (Subgroup.centralizer ({α} : Set (MulAut G))).subgroupOf H
  let e (x : K) : MulAut G := (x.val : MulAut G)
  let F := {x : frattini G // α (x : G) = (x : G)}
  have hcomm (x : K) : Commute (e x) α :=
    Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_subgroupOf.mp x.property)
  let delta (x : K) (y : G) : frattini G :=
    ⟨e x y / y, QuotientGroup.eq_iff_div_mem.mp
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp x.val.property) (QuotientGroup.mk y))⟩
  let code (x : K) : (B → F) × (I → frattini G) :=
    (fun i => ⟨delta x (f i), by
      change α (e x (f i) / f i) = e x (f i) / f i
      have h : e x (α (f i)) = α (e x (f i)) := DFunLike.congr_fun (hcomm x).eq (f i)
      rw [map_div, ← h, hf]⟩, fun i => delta x (u i))
  have hdiff (x : K) (y : G) : (delta x y : G) * y = e x y := div_mul_cancel _ _
  have hinj : Function.Injective code := by
    intro x y hxy
    have heq (z : G) (h : delta x z = delta y z) : e x z = e y z := by
      rw [← hdiff x z, ← hdiff y z, h]
    have hfixed (i : B) : e x (f i) = e y (f i) :=
      heq _ (congrArg Subtype.val (congrFun (congrArg Prod.fst hxy) i))
    have hseed (i : I) : e x (u i) = e y (u i) :=
      heq _ (congrFun (congrArg Prod.snd hxy) i)
    have hhom : (e x).toMonoidHom = (e y).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ (⟨i, rfl⟩ | ⟨⟨j, k⟩, rfl⟩)
      · exact hfixed i
      · have hx := DFunLike.congr_fun ((hcomm x).pow_right (j : ℕ)).eq (u k)
        have hy := DFunLike.congr_fun ((hcomm y).pow_right (j : ℕ)).eq (u k)
        change e x ((α ^ (j : ℕ)) (u k)) = (α ^ (j : ℕ)) (e x (u k)) at hx
        change e y ((α ^ (j : ℕ)) (u k)) = (α ^ (j : ℕ)) (e y (u k)) at hy
        exact hx.trans ((congrArg (α ^ (j : ℕ)) (hseed k)).trans hy.symm)
    apply Subtype.ext
    apply Subtype.ext
    exact MulEquiv.ext (fun z => DFunLike.congr_fun hhom z)
  calc
    Nat.card K ≤ Nat.card ((B → F) × (I → frattini G)) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fun]

end Erdos1160

/--
info: 'Erdos1160.card_frattini_kernel_centralizer_le_of_orbit_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_kernel_centralizer_le_of_orbit_generators
