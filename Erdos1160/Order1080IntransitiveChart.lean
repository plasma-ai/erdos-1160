module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Push

/-!
# Intransitive point stabilizers at order 1080

A Sylow three subgroup of an order-108 point stabilizer acts without
fixed points on the other nine points. Each orbit of the stabilizer
therefore has size divisible by three. In the intransitive case,
relabel the points so that the stabilizer preserves a six-point block
and its three-point complement.
-/

@[expose] public section

namespace Erdos1160

open Equiv MulAction

private theorem card_set_add_card_compl {α : Type*} [Finite α] (s : Set α) :
    Nat.card s + Nat.card (sᶜ : Set α) = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.Set.sumCompl s)

private theorem order1080_no_sylow_three_fixed_point {G α : Type*} [Group G] [Finite G]
    [Finite α] [MulAction G α] (P : Subgroup G) (hP : Nat.card P = 27)
    (hp : IsPGroup 3 P) (hα : Nat.card α = 9)
    (hf : Function.Injective (MulAction.toPermHom G α)) (a : α) :
    a ∉ fixedPoints P α := by
  classical
  intro ha
  let S : Set α := (fixedPoints P α)ᶜ
  have hstable (g : P) (x : α) (hx : x ∈ S) : g • x ∈ S := by
    intro hg
    have he : g • x = x := MulAction.injective g ((mem_fixedPoints.mp hg) g)
    exact hx (he ▸ hg)
  let : MulAction P S :=
    { smul := fun g x => ⟨g • (x : α), hstable g x x.property⟩
      one_smul := fun x => Subtype.ext (one_smul P (x : α))
      mul_smul := fun g h x => Subtype.ext (mul_smul g h (x : α)) }
  let f := MulAction.toPermHom P S
  have hfinj : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply hf
    apply Equiv.ext
    intro x
    change g • x = h • x
    by_cases hx : x ∈ fixedPoints P α
    · exact ((mem_fixedPoints.mp hx) g).trans ((mem_fixedPoints.mp hx) h).symm
    · exact congrArg (fun σ : Perm S => (σ ⟨x, hx⟩ : α)) he
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod := hp.card_modEq_card_fixedPoints α
  rw [hα] at hmod
  change 9 % 3 = Nat.card (fixedPoints P α) % 3 at hmod
  let : Nonempty (fixedPoints P α) := ⟨⟨a, ha⟩⟩
  have hpos : 0 < Nat.card (fixedPoints P α) := Nat.card_pos
  have hsum : Nat.card (fixedPoints P α) + Nat.card S = 9 :=
    (card_set_add_card_compl (fixedPoints P α)).trans hα
  have hS : Nat.card S ≤ 6 := by omega
  have hd : 27 ∣ (Nat.card S).factorial := by
    simpa only [hP, Nat.card_perm] using Subgroup.card_dvd_of_injective f hfinj
  exact (by decide : ¬ 27 ∣ (6 : ℕ).factorial) (hd.trans (Nat.factorial_dvd_factorial hS))

/-- An intransitive faithful action of a group of order 108 on nine points
has an invariant subset of size six. -/
theorem order1080_exists_invariant_six {G α : Type*} [Group G] [Finite G] [Finite α]
    [MulAction G α] (hG : Nat.card G = 108) (hα : Nat.card α = 9)
    (hf : Function.Injective (MulAction.toPermHom G α)) (hn : ¬ IsPretransitive G α) :
    ∃ s : Set α, Nat.card s = 6 ∧ ∀ g : G, Set.MapsTo (g • ·) s s := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  have hP : Nat.card P = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 4) hG (by decide)).1
  have hfix := order1080_no_sylow_three_fixed_point P.toSubgroup hP P.isPGroup' hα hf
  have hn' : ¬ ∀ a b : α, ∃ g : G, g • a = b := fun h => hn ⟨h⟩
  push Not at hn'
  obtain ⟨a, b, hab⟩ := hn'
  let O := orbit G a
  have hb : b ∉ O := by
    rintro ⟨g, hg⟩
    exact hab g hg
  let : Nonempty O := ⟨⟨a, mem_orbit_self a⟩⟩
  let : Nonempty (Oᶜ : Set α) := ⟨⟨b, hb⟩⟩
  have hOpos : 0 < Nat.card O := Nat.card_pos
  have hCpos : 0 < Nat.card (Oᶜ : Set α) := Nat.card_pos
  let : IsEmpty (fixedPoints P O) := ⟨fun x => by
    apply hfix (x.val : α)
    exact mem_fixedPoints.mpr fun g =>
      congrArg (fun y : O => (y : α)) ((mem_fixedPoints.mp x.property) g)⟩
  have hd : 3 ∣ Nat.card O := Nat.modEq_zero_iff_dvd.mp (by
    simpa only [Nat.card_of_isEmpty] using P.isPGroup'.card_modEq_card_fixedPoints O)
  have hsum := (card_set_add_card_compl O).trans hα
  have hsize : Nat.card O = 3 ∨ Nat.card O = 6 := by omega
  rcases hsize with h₃ | h₆
  · refine ⟨Oᶜ, by omega, fun g x hx hgx => ?_⟩
    apply hx
    simpa only [inv_smul_smul] using mapsTo_smul_orbit g⁻¹ a hgx
  · exact ⟨O, h₆, fun g => mapsTo_smul_orbit g a⟩

/-- Relabel an intransitive order-108 permutation action so that its image
lies in the product of the symmetric groups on six and three points. -/
theorem order1080_relabel_intransitive_to_blocks {G α : Type*} [Group G] [Finite G]
    [Finite α] [MulAction G α] (hG : Nat.card G = 108) (hα : Nat.card α = 9)
    (hf : Function.Injective (MulAction.toPermHom G α)) (hn : ¬ IsPretransitive G α) :
    ∃ e : α ≃ Fin 9, ∀ g : G, e.permCongr (MulAction.toPermHom G α g) ∈
      (finSumFinEquiv.permCongrHom.toMonoidHom.comp
        (Perm.sumCongrHom (Fin 6) (Fin 3))).range := by
  classical
  obtain ⟨s, hs, hstable⟩ := order1080_exists_invariant_six hG hα hf hn
  have hc : Nat.card (sᶜ : Set α) = 3 := by
    have hsum := (card_set_add_card_compl s).trans hα
    omega
  let eL : s ≃ Fin 6 := (Finite.equivFin s).trans (finCongr hs)
  let eR : (sᶜ : Set α) ≃ Fin 3 := (Finite.equivFin _).trans (finCongr hc)
  let e₀ : α ≃ Fin 6 ⊕ Fin 3 := (Equiv.Set.sumCompl s).symm.trans (Equiv.sumCongr eL eR)
  let e : α ≃ Fin 9 := e₀.trans finSumFinEquiv
  have heL (x : s) : e₀ (x : α) = Sum.inl (eL x) := by
    change Equiv.sumCongr eL eR ((Equiv.Set.sumCompl s).symm (x : α)) = _
    rw [Equiv.Set.sumCompl_symm_apply_of_mem x.property]
    rfl
  refine ⟨e, fun g => ?_⟩
  let ρ := MulAction.toPermHom G α g
  let L := Set.range (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 3)
  have hm : Set.MapsTo (e₀.permCongr ρ) L L := by
    rintro _ ⟨k, rfl⟩
    let x : s := eL.symm k
    let y : s := ⟨g • (x : α), hstable g x.property⟩
    have hx : e₀ (x : α) = Sum.inl k := by rw [heL, eL.apply_symm_apply]
    refine ⟨eL y, ?_⟩
    rw [← hx, Equiv.permCongr_apply, e₀.symm_apply_apply]
    exact (heL y).symm
  obtain ⟨k, hk⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
  refine ⟨k, ?_⟩
  change finSumFinEquiv.permCongr (Perm.sumCongrHom (Fin 6) (Fin 3) k) = e.permCongr ρ
  rw [hk]
  rfl

end Erdos1160

/-- info: 'Erdos1160.order1080_relabel_intransitive_to_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1080_relabel_intransitive_to_blocks
