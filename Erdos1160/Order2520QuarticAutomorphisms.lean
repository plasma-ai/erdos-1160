module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finite.Perm

/-!
# Automorphisms of a connected quartic graph
-/

@[expose] public section

open MulAction Subgroup Finset

namespace Erdos1160

variable {A X : Type*} [Group A] [Finite A] [MulAction A X] [Finite X]

/-- Adding a set of new vertices costs at most the number of permutations of that set
when all elements of the previous pointwise stabilizer preserve it. -/
private theorem card_fixing_add_vertices (S U : Set X)
    (hu : ∀ g : fixingSubgroup A S, ∀ x, g.val • x ∈ U ↔ x ∈ U) :
    Nat.card (fixingSubgroup A S) ≤ (Nat.card U).factorial * Nat.card (fixingSubgroup A (S ∪ U)) := by
  classical
  let H := fixingSubgroup A S
  let f : H →* Equiv.Perm U :=
    { toFun := fun g => (MulAction.toPermHom A X g.val).subtypePerm (hu g)
      map_one' := Equiv.ext fun x => Subtype.ext (one_smul A x.val)
      map_mul' := fun a b => Equiv.ext fun x => Subtype.ext (mul_smul a.val b.val x.val) }
  have hk (g : f.ker) : g.val.val ∈ fixingSubgroup A (S ∪ U) := by
    apply (mem_fixingSubgroup_iff A).mpr
    intro x hx
    rcases hx with hs | ht
    · exact ((mem_fixingSubgroup_iff A).mp g.val.property) x hs
    · exact congrArg (fun e : Equiv.Perm U => (e ⟨x, ht⟩).val)
        (show f g.val = 1 from g.property)
  let inject (g : f.ker) : fixingSubgroup A (S ∪ U) := ⟨g.val.val, hk g⟩
  have hi : Function.Injective inject := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun g : fixingSubgroup A (S ∪ U) => g.val) h))
  have hr : Nat.card f.range ≤ (Nat.card U).factorial := (Nat.card_le_card_of_injective
    (fun g : f.range => g.val) Subtype.val_injective).trans_eq Nat.card_perm
  rw [← card_ker_mul_card_range f, Nat.mul_comm]
  exact Nat.mul_le_mul hr (Nat.card_le_card_of_injective inject hi)

private theorem exists_adjacent_outside {Y : Type*} (Γ : SimpleGraph Y) (hc : Γ.Preconnected)
    (S : Set Y) (x : Y) (hx : x ∈ S) (y : Y) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, Γ.Adj u v := by
  by_contra! hn
  have closed {u v : Y} (hu : u ∈ S) (ha : Γ.Adj u v) : v ∈ S := by
    by_contra hv
    exact hn u hu v hv ha
  have along {u v : Y} (p : Γ.Walk u v) : u ∈ S → v ∈ S := by
    induction p with
    | nil => exact id
    | cons ha _ ih => exact fun hu => ih (closed hu ha)
  exact hy (along (hc x y).some hx)

/-- A faithful group of automorphisms of a connected quartic graph on 35 vertices
has order at most 35 times 24 times two to the thirtieth. -/
theorem card_of_quartic_action_35 (Γ : SimpleGraph X) (hX : Nat.card X = 35)
    (hc : Γ.Connected) (hd : ∀ x, (Γ.neighborSet x).ncard = 4)
    (ha : ∀ (a : A) (x y : X), Γ.Adj (a • x) (a • y) ↔ Γ.Adj x y)
    (hf : Function.Injective (MulAction.toPermHom A X)) :
    Nat.card A ≤ 35 * 24 * 2 ^ 30 := by
  classical
  let grow (S : Set X) := ∀ u ∈ S, ∃ v ∈ S, Γ.Adj u v
  have bound (S : Set X) (hne : S.Nonempty) (hseen : grow S) :
      Nat.card (fixingSubgroup A S) ≤ 2 ^ Sᶜ.ncard := by
    generalize hn : Sᶜ.ncard = n
    induction n using Nat.strong_induction_on generalizing S with
    | h n ih =>
      by_cases hs : S = Set.univ
      · subst S
        have hbot : fixingSubgroup A (Set.univ : Set X) = ⊥ := by
          apply eq_bot_iff.mpr
          intro a hm
          apply mem_bot.mpr
          apply hf
          rw [map_one]
          exact Equiv.ext fun x => ((mem_fixingSubgroup_iff A).mp hm) x (Set.mem_univ _)
        rw [hbot, card_bot]
        exact Nat.one_le_two_pow
      obtain ⟨r, hr⟩ := hne
      obtain ⟨s, hs'⟩ := Set.ne_univ_iff_exists_notMem S |>.mp hs
      obtain ⟨u, hu, v, hv, huv⟩ := exists_adjacent_outside Γ hc.preconnected S r hr s hs'
      let U := Γ.neighborSet u \ S
      have hU : U.Nonempty := ⟨v, huv, hv⟩
      have hdis : Disjoint S U := Set.disjoint_left.mpr fun _ hx hU => hU.2 hx
      have hneigh : (Γ.neighborSet u ∩ S).Nonempty := by
        obtain ⟨w, hw, huw⟩ := hseen u hu
        exact ⟨w, huw, hw⟩
      have hsmall : U.ncard ≤ 3 := by
        have hu := Set.ncard_union_eq (show Disjoint U (Γ.neighborSet u ∩ S) from
          Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2)
        have he : U ∪ (Γ.neighborSet u ∩ S) = Γ.neighborSet u := by
          dsimp [U]; grind
        rw [he, hd] at hu
        have hp := hneigh.ncard_pos
        omega
      have hfix (g : fixingSubgroup A S) (a : X) : g.val • a ∈ S ↔ a ∈ S := by
        constructor
        · intro h
          have h' := ((mem_fixingSubgroup_iff A).mp (g⁻¹).property) _ h
          change g.val⁻¹ • (g.val • a) = g.val • a at h'
          rw [inv_smul_smul] at h'
          exact h'.symm ▸ h
        · intro h
          rwa [((mem_fixingSubgroup_iff A).mp g.property) a h]
      have hcost := card_fixing_add_vertices (A := A) S U (fun g a => by
        change (Γ.Adj u (g.val • a) ∧ g.val • a ∉ S) ↔ Γ.Adj u a ∧ a ∉ S
        have hu' := ((mem_fixingSubgroup_iff A).mp g.property) u hu
        have hrel := ha g.val u a
        rw [hu'] at hrel
        rw [hrel, hfix])
      have hstep : (S ∪ U)ᶜ.ncard + U.ncard = Sᶜ.ncard := by
        have h1 := Set.ncard_add_ncard_compl S
        have h2 := Set.ncard_add_ncard_compl (S ∪ U)
        rw [Set.ncard_union_eq hdis] at h2
        omega
      have hp := hU.ncard_pos
      have hs' := ih (S ∪ U)ᶜ.ncard (by omega) (S ∪ U)
        ⟨r, Or.inl hr⟩ (by
          intro w hw
          rcases hw with hw | hw
          · obtain ⟨b, hb, hwb⟩ := hseen w hw
            exact ⟨b, Or.inl hb, hwb⟩
          · exact ⟨u, Or.inl hu, Γ.adj_symm hw.1⟩) rfl
      have hfact : (Nat.card U).factorial ≤ 2 ^ U.ncard := by
        rw [Nat.card_coe_set_eq]
        have hcases : U.ncard = 1 ∨ U.ncard = 2 ∨ U.ncard = 3 := by omega
        rcases hcases with h | h | h <;> rw [h] <;> decide
      refine hcost.trans ((Nat.mul_le_mul hfact hs').trans_eq ?_)
      rw [← pow_add, Nat.add_comm, hstep, hn]
  obtain ⟨x⟩ := hc.nonempty
  let S := {x} ∪ Γ.neighborSet x
  have hx : S.Nonempty := ⟨x, Or.inl rfl⟩
  have hseen : grow S := by
    intro u hu
    rcases hu with hu | hu
    · have he : u = x := hu
      subst u
      obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (Γ.neighborSet x).ncard by rw [hd]; decide)
      exact ⟨y, Or.inr hy, hy⟩
    · exact ⟨x, Or.inl rfl, Γ.adj_symm hu⟩
  have hrem : Sᶜ.ncard = 30 := by
    have hh := Set.ncard_add_ncard_compl S
    have hdis : Disjoint ({x} : Set X) (Γ.neighborSet x) := by simp
    change (({x} : Set X) ∪ Γ.neighborSet x).ncard + Sᶜ.ncard = Nat.card X at hh
    rw [Set.ncard_union_eq hdis, Set.ncard_singleton, hd, hX] at hh
    omega
  have hroot := card_fixing_add_vertices (A := A) ({x} : Set X) (Γ.neighborSet x)
    (fun g y => by
      have hh := ((mem_fixingSubgroup_iff A).mp g.property) x (Set.mem_singleton _)
      change Γ.Adj x (g.val • y) ↔ Γ.Adj x y
      have he := ha g.val x y
      rwa [hh] at he)
  have hstab : stabilizer A x = fixingSubgroup A ({x} : Set X) := by
    ext a
    simp [mem_fixingSubgroup_iff, mem_stabilizer_iff]
  have hprod := Nat.card_congr (orbitProdStabilizerEquivGroup A x)
  rw [Nat.card_prod, hstab] at hprod
  have horb := (Nat.card_le_card_of_injective (fun y : orbit A x => y.val) Subtype.val_injective).trans_eq hX
  have hs := bound S hx hseen
  rw [hrem] at hs
  rw [Nat.card_coe_set_eq (Γ.neighborSet x), hd x] at hroot
  rw [← hprod]
  exact (Nat.mul_le_mul horb (hroot.trans (Nat.mul_le_mul_left _ hs))).trans_eq (by decide)

end Erdos1160
