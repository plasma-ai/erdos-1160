module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Centrality of a kernel of order three over the alternating group on five letters

Conjugation on the kernel factors through the simple quotient because the
kernel is cyclic. The automorphism group of the kernel has order two, so
the induced action is trivial.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- A normal subgroup of order three with alternating quotient on five letters is central. -/
theorem le_center_of_card_three_quotient_alternating_five {G : Type*} [Group G]
    {K : Subgroup G} [K.Normal] (hK : Nat.card K = 3)
    (e : G ⧸ K ≃* alternatingGroup (Fin 5)) : K ≤ Subgroup.center G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; decide)
  let : IsCyclic K := isCyclic_of_prime_card hK
  let : Finite (MulAut K) := Finite.of_injective
    (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  let : IsSimpleGroup (G ⧸ K) := e.isSimpleGroup
  have hAut : Nat.card (MulAut K) = 2 := by
    rw [IsCyclic.card_mulAut, hK]
    decide
  have hQ : Nat.card (G ⧸ K) = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hker : K ≤ (MulAut.conjNormal (H := K)).ker := by
    intro k hk
    apply MonoidHom.mem_ker.mpr
    rw [MulAut.conjNormal_val (h := (⟨k, hk⟩ : K))]
    apply MulEquiv.ext
    intro x
    exact (show Commute (⟨k, hk⟩ : K) x from
      (IsCyclic.isMulCommutative (α := K)).is_comm.comm _ _).mul_inv_cancel
  let f := QuotientGroup.lift K (MulAut.conjNormal (H := K)) hker
  have hf : f.ker = ⊤ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with h | h
    · have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp h)
      rw [hQ, hAut] at hle
      exact ((by decide : ¬ 60 ≤ 2) hle).elim
    · exact h
  intro k hk
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : f (QuotientGroup.mk' K g) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [hf]
    exact Subgroup.mem_top _
  change MulAut.conjNormal (H := K) g = 1 at hg
  have hc : g * k * g⁻¹ = k :=
    congrArg (fun z : K => (z : G)) (DFunLike.congr_fun hg (⟨k, hk⟩ : K))
  exact mul_inv_eq_iff_eq_mul.mp hc

/--
info: 'Erdos1160.le_center_of_card_three_quotient_alternating_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_center_of_card_three_quotient_alternating_five

end Erdos1160
