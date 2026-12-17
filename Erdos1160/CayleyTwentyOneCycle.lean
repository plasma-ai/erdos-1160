module

public import Erdos1160.CayleyTwentyOneGraph
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finite.Perm

/-!
# The rooted stabilizer of the cyclic exceptional graph
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- Vertices along consecutive powers of the cyclic generator labeled 13. -/
def cayley21CycleVertex (n : ℕ) : Fin 21 :=
  Fin.ofNat 21 ((6 * n) % 7 + 7 * (n % 3))

private def cycleAdj := cayley21Adj 1 [13, 15]

private theorem cayley21CycleVertex_injective :
    Function.Injective (fun n : Fin 21 => cayley21CycleVertex n.val) := by
  let inverse (v : Fin 21) : Fin 21 := Fin.ofNat 21 (6 * (v.val % 7) + 7 * (v.val / 7))
  have hinverse : Function.LeftInverse inverse (fun n : Fin 21 => cayley21CycleVertex n.val) := by
    change ∀ n : Fin 21, inverse (cayley21CycleVertex n.val) = n
    decide +kernel
  exact hinverse.injective

private theorem cayley21Cycle_neighbors (n : Fin 19) (v : Fin 21) :
    cycleAdj (cayley21CycleVertex (n.val + 1)) v = true ↔
      v = cayley21CycleVertex n.val ∨ v = cayley21CycleVertex (n.val + 2) := by
  have h : ∀ j : Fin 19,
      orderTwentyOneMul 1 (cayley21CycleVertex (j.val + 1)) 13 = cayley21CycleVertex (j.val + 2) ∧
        orderTwentyOneMul 1 (cayley21CycleVertex (j.val + 1)) 15 = cayley21CycleVertex j.val := by
    decide +kernel
  simp only [cycleAdj, cayley21Adj, List.any_cons, List.any_nil, Bool.or_false,
    (h n).1, (h n).2, Bool.or_eq_true, beq_iff_eq]
  exact or_comm.trans (or_congr eq_comm eq_comm)

private theorem cayley21Cycle_neighbors_zero (v : Fin 21) :
    cycleAdj 0 v = true ↔ v = 13 ∨ v = 15 := by
  have h13 : orderTwentyOneMul 1 0 13 = 13 := by decide
  have h15 : orderTwentyOneMul 1 0 15 = 15 := by decide
  simp only [cycleAdj, cayley21Adj, List.any_cons, List.any_nil, Bool.or_false,
    h13, h15, Bool.or_eq_true, beq_iff_eq]
  exact or_congr eq_comm eq_comm

private theorem cayley21Cycle_eq_id_of_fix_root_neighbor (p : Perm (Fin 21))
    (hAdj : ∀ i j, cycleAdj (p i) (p j) = cycleAdj i j) (h0 : p 0 = 0) (h1 : p 13 = 13) :
    p = 1 := by
  let Fixed (n : ℕ) := p (cayley21CycleVertex n) = cayley21CycleVertex n
  have hsucc (n : ℕ) (hn : n < 19) (ha : Fixed n) (hb : Fixed (n + 1)) : Fixed (n + 2) := by
    have hmem := cayley21Cycle_neighbors ⟨n, hn⟩ (cayley21CycleVertex (n + 2))
    have hAdj' := (hAdj (cayley21CycleVertex (n + 1)) (cayley21CycleVertex (n + 2))).trans
      (hmem.mpr (Or.inr rfl))
    have hm : cycleAdj (cayley21CycleVertex (n + 1)) (p (cayley21CycleVertex (n + 2))) = true := by
      change p (cayley21CycleVertex (n + 1)) = cayley21CycleVertex (n + 1) at hb
      rwa [hb] at hAdj'
    rcases (cayley21Cycle_neighbors ⟨n, hn⟩ _).mp hm with h | h
    · have hacc := p.injective (h.trans ha.symm)
      have heq : (⟨n + 2, by omega⟩ : Fin 21) = ⟨n, by omega⟩ :=
        cayley21CycleVertex_injective hacc
      exact (Nat.ne_of_gt (by omega : n < n + 2) (congrArg Fin.val heq)).elim
    · exact h
  have hpair (n : ℕ) (hn : n ≤ 19) : Fixed n ∧ Fixed (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      have hp := ih (by omega)
      exact ⟨hp.2, hsucc n (by omega) hp.1 hp.2⟩
  apply Equiv.ext
  intro v
  change p v = v
  obtain ⟨n, rfl⟩ := Finite.surjective_of_injective cayley21CycleVertex_injective v
  by_cases hn : n.val ≤ 19
  · exact (hpair _ hn).1
  · have h20 : n.val = 20 := by have h := n.isLt; omega
    change Fixed n.val
    rw [h20]
    exact (hpair 19 (by decide)).2

/-- A rooted automorphism of the cyclic exceptional graph is determined by
its image of vertex 13. -/
theorem card_cayley21Cycle_rootedAut_le :
    Nat.card (Cayley21RootedAut (cayley21Adj 1 [13, 15])) ≤ 2 := by
  classical
  let X := Cayley21RootedAut cycleAdj
  let V : Finset (Fin 21) := {13, 15}
  let code (f : X) : V := ⟨f.val 13, by
    have ha : cycleAdj 0 (f.val 13) = true := by
      have h := f.property.2 0 13
      rw [f.property.1] at h
      exact h.trans (by decide)
    have hmem := (cayley21Cycle_neighbors_zero _).mp ha
    simpa only [V, Finset.mem_insert, Finset.mem_singleton] using hmem⟩
  have hi : Function.Injective code := by
    intro f g hfg
    have h13 : f.val 13 = g.val 13 := congrArg Subtype.val hfg
    let k := f.val.trans g.val.symm
    have hfix (v : Fin 21) (hv : f.val v = g.val v) : k v = v := by
      change g.val.symm (f.val v) = v
      rw [hv, Equiv.symm_apply_apply]
    have hAdj (i j : Fin 21) : cycleAdj (k i) (k j) = cycleAdj i j := calc
      _ = cycleAdj (g.val (k i)) (g.val (k j)) := (g.property.2 _ _).symm
      _ = cycleAdj (f.val i) (f.val j) := by simp [k]
      _ = _ := f.property.2 _ _
    have hk := cayley21Cycle_eq_id_of_fix_root_neighbor k hAdj
      (hfix 0 (f.property.1.trans g.property.1.symm)) (hfix 13 h13)
    apply Subtype.ext
    apply Equiv.ext
    intro v
    apply g.val.symm.injective
    simpa only [k, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply]
      using congrArg (fun p : Perm (Fin 21) => p v) hk
  exact (Nat.card_le_card_of_injective code hi).trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide)

end Erdos1160

/-- info: 'Erdos1160.card_cayley21Cycle_rootedAut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_cayley21Cycle_rootedAut_le
