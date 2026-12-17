module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Erdos1160

private abbrev Plane := ZMod 5 × ZMod 5
private abbrev PlaneAut := MulAut (Multiplicative Plane)
private abbrev CyclicFour := Multiplicative (ZMod 4)

private def firstAxis : Plane := (1, 0)
private def secondAxis : Plane := (0, 1)

private def basisImages (a : PlaneAut) : Plane × Plane :=
  (Multiplicative.toAdd (a (Multiplicative.ofAdd firstAxis)),
    Multiplicative.toAdd (a (Multiplicative.ofAdd secondAxis)))

private def mapFromBasis (images : Plane × Plane) (x : Plane) : Plane :=
  x.1 • images.1 + x.2 • images.2

private theorem aut_eq_mapFromBasis (a : PlaneAut) (x : Plane) :
    Multiplicative.toAdd (a (Multiplicative.ofAdd x)) = mapFromBasis (basisImages a) x := by
  let additive : Plane ≃+ Plane := a.toAdditive
  let f := additive.toAddMonoidHom.toZModLinearMap 5
  change f x = x.1 • f firstAxis + x.2 • f secondAxis
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [firstAxis, secondAxis]

private theorem basisImages_injective : Function.Injective basisImages := by
  intro a b h
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  have h' := congrFun (congrArg mapFromBasis h) (Multiplicative.toAdd x)
  rw [← aut_eq_mapFromBasis, ← aut_eq_mapFromBasis] at h'
  exact h'

private theorem aut_pow_eq_iterate (a : PlaneAut) (n : ℕ) (x : Plane) :
    Multiplicative.toAdd ((a ^ n) (Multiplicative.ofAdd x)) = (mapFromBasis (basisImages a))^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, MulAut.mul_apply, Function.iterate_succ_apply, ← aut_eq_mapFromBasis a x]
    exact ih _

private def fixesBasis (n : ℕ) (images : Plane × Plane) : Prop :=
  let f := mapFromBasis images
  f^[n] firstAxis = firstAxis ∧ f^[n] secondAxis = secondAxis

private instance (n : ℕ) (images : Plane × Plane) : Decidable (fixesBasis n images) := by
  unfold fixesBasis
  infer_instance

private theorem card_plane_aut_pow_eq_one_le (n : ℕ) :
    Nat.card {a : PlaneAut // a ^ n = 1} ≤ Nat.card {images : Plane × Plane // fixesBasis n images} := by
  let encode (a : {a : PlaneAut // a ^ n = 1}) : {images : Plane × Plane // fixesBasis n images} :=
    ⟨basisImages a.1, by
      dsimp only [fixesBasis]
      rw [← aut_pow_eq_iterate, ← aut_pow_eq_iterate, a.2]
      exact ⟨rfl, rfl⟩⟩
  exact Nat.card_le_card_of_injective encode fun a b h =>
    Subtype.ext (basisImages_injective (congrArg Subtype.val h))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem card_fixesBasis_two : Nat.card {images : Plane × Plane // fixesBasis 2 images} = 32 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem card_fixesBasis_four : Nat.card {images : Plane × Plane // fixesBasis 4 images} = 184 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- At most 32 automorphisms of the elementary abelian group of order 25 square to the identity. -/
theorem card_involutions_elementary_five_plane_le :
    Nat.card {a : MulAut (Multiplicative (ZMod 5 × ZMod 5)) // a ^ 2 = 1} ≤ 32 :=
  (card_plane_aut_pow_eq_one_le 2).trans_eq card_fixesBasis_two

/-- At most 184 actions of the cyclic group of order four on the elementary abelian group
of order 25 arise, before taking isomorphism classes of semidirect products. -/
theorem card_cyclic_four_elementary_five_actions_le :
    Nat.card (Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 5 × ZMod 5))) ≤ 184 := by
  obtain ⟨z, hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic CyclicFour)
  have hgen (x : CyclicFour) : x ∈ Subgroup.zpowers z := by rw [hz]; exact Subgroup.mem_top x
  have hcard : Nat.card CyclicFour = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hz4 : z ^ 4 = 1 := by simpa only [hcard] using (pow_card_eq_one' (x := z))
  let encode (φ : CyclicFour →* PlaneAut) : {a : PlaneAut // a ^ 4 = 1} :=
    ⟨φ z, by rw [← map_pow, hz4, map_one]⟩
  calc
    _ ≤ Nat.card {a : PlaneAut // a ^ 4 = 1} := Nat.card_le_card_of_injective encode fun φ ψ h =>
      (MonoidHom.eq_iff_eq_on_generator hgen φ ψ).2 (congrArg Subtype.val h)
    _ ≤ 184 := (card_plane_aut_pow_eq_one_le 4).trans_eq card_fixesBasis_four

end Erdos1160
