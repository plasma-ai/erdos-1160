module

public import Erdos1160.FrattiniActionConjugacy

import Mathlib.Tactic.Group

/-!
# Intertwining prime-order lifts by a kernel element
-/

@[expose] public section

namespace Erdos1160

/-- Two lifts of the same embedded prime-order group are conjugate by an
element of the kernel when the kernel order is prime to the lifted order. -/
theorem exists_intertwiner_mem_ker_of_prime_card
    {E Q K : Type*} [Group E] [Finite E] [Group Q] [Group K]
    {p : ℕ} [Fact p.Prime] (f : E →* Q) (a b : K →* E)
    (hK : Nat.card K = p) (hker : ¬ p ∣ Nat.card f.ker)
    (hproj : f.comp a = f.comp b) (hinj : Function.Injective (f.comp a)) :
    ∃ g ∈ f.ker, ∀ k, g * a k = b k * g := by
  let X := a.range
  let Y := b.range
  let T := (f.comp a).range
  let B := T.comap f
  let fB := f.domRestrict B
  have hinjb : Function.Injective (f.comp b) := hproj ▸ hinj
  have ha : Function.Injective a := fun _ _ h => hinj (congrArg f h)
  have hb : Function.Injective b := fun _ _ h => hinjb (congrArg f h)
  have hX : Nat.card X = p :=
    (Nat.card_congr (MonoidHom.ofInjective ha).symm.toEquiv).trans hK
  have hY : Nat.card Y = p :=
    (Nat.card_congr (MonoidHom.ofInjective hb).symm.toEquiv).trans hK
  have hXmap : X.map f = T := (MonoidHom.range_comp f a).symm
  have hYmap : Y.map f = T :=
    (MonoidHom.range_comp f b).symm.trans (congrArg MonoidHom.range hproj.symm)
  have hXB : X ≤ B := by
    change X ≤ T.comap f
    rw [← hXmap]
    exact X.le_comap_map f
  have hYB : Y ≤ B := by
    change Y ≤ T.comap f
    rw [← hYmap]
    exact Y.le_comap_map f
  have hkerB : ¬ p ∣ Nat.card fB.ker := by
    change ¬ p ∣ Nat.card (f.domRestrict B).ker
    rw [MonoidHom.ker_domRestrict,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (f.ker_le_comap T)).toEquiv]
    exact hker
  have hmap (Z : Subgroup E) (hZ : Z ≤ B) :
      (Z.subgroupOf B).map fB = Z.map f := by
    change (Z.subgroupOf B).map (f.comp B.subtype) = _
    rw [← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hZ]
  obtain ⟨u, hu⟩ := conjugate_prime_subgroups_of_map_eq fB hkerB (X.subgroupOf B)
    (Y.subgroupOf B)
    ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hXB).toEquiv).trans hX)
    ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hYB).toEquiv).trans hY)
    (((hmap X hXB).trans hXmap).trans ((hmap Y hYB).trans hYmap).symm)
  have huact (k : K) : (u : E) * a k * (u : E)⁻¹ ∈ Y := by
    let x : B := ⟨a k, hXB ⟨k, rfl⟩⟩
    have hx : x ∈ X.subgroupOf B := ⟨k, rfl⟩
    have hux : MulAut.conj u x ∈ Y.subgroupOf B := by
      rw [← hu]
      exact Subgroup.mem_map_of_mem _ hx
    exact hux
  have huB : f (u : E) ∈ (f.comp b).range := by
    rw [← hproj]
    exact u.property
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp huB
  let g := (b c)⁻¹ * (u : E)
  have hg : f g = 1 := by
    change f ((b c)⁻¹ * (u : E)) = 1
    rw [map_mul, map_inv, show f (b c) = f (u : E) from hc, inv_mul_cancel]
  refine ⟨g, MonoidHom.mem_ker.mpr hg, ?_⟩
  intro k
  have hmem : g * a k * g⁻¹ ∈ Y := by
    have he : g * a k * g⁻¹ = (b c)⁻¹ * ((u : E) * a k * (u : E)⁻¹) * b c := by
      dsimp only [g]
      group
    rw [he]
    exact Y.mul_mem (Y.mul_mem (Y.inv_mem ⟨c, rfl⟩) (huact k)) ⟨c, rfl⟩
  obtain ⟨j, hj⟩ := MonoidHom.mem_range.mp hmem
  have hjk : j = k := hinjb (by
    change f (b j) = f (b k)
    rw [hj, map_mul, map_mul, map_inv, hg, one_mul, inv_one, mul_one]
    exact DFunLike.congr_fun hproj k)
  calc
    g * a k = (g * a k * g⁻¹) * g := by group
    _ = b k * g := by rw [← hj, hjk]

end Erdos1160

/-- info: 'Erdos1160.exists_intertwiner_mem_ker_of_prime_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_intertwiner_mem_ker_of_prime_card
