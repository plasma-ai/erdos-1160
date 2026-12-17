module

public import Erdos1160.PrimitiveFullSylowThree
public import Erdos1160.SylowCore
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Primitive actions at order 3600
-/

public section

open Equiv MulAction Finset Subgroup
open scoped Pointwise

namespace Erdos1160

/-- In degrees ten and twelve, any nontrivial block system for a transitive
simple group would give a faithful action on at most half the points. -/
theorem order3600_simple_action_preprimitive {G X : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Finite X] [MulAction G X] [IsPretransitive G X] (x : X)
    (hd : Nat.card X = 10 ∨ Nat.card X = 12)
    (hsmall : ¬ Nat.card G ∣ (Nat.card X / 2).factorial) : IsPreprimitive G X := by
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let H := stabilizer G x
  have hi : H.index = Nat.card X := index_stabilizer_of_transitive G x
  apply (isCoatom_stabilizer_iff_preprimitive G x).mp
  refine ⟨fun h => (by omega : Nat.card X ≠ 1) (hi.symm.trans (Subgroup.index_eq_one.mpr h)), ?_⟩
  intro K hHK
  by_contra hK
  have hkcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun ht => hK (top_le_iff.mp (ht ▸ K.normalCore_le)))
  have hfac := card_core_quotient_dvd_factorial K
  rw [hkcore, ← Subgroup.index_eq_card, Subgroup.index_bot] at hfac
  have hdiv := Subgroup.index_dvd_of_le hHK.le
  have hne : K.index ≠ H.index := fun he => hHK.ne (Subgroup.eq_of_index_dvd_index hHK.le he.symm.dvd)
  rw [hi] at hdiv hne
  have he : K.index ≤ Nat.card X / 2 := by
    rcases hd with hd | hd
    · rw [hd] at hdiv hne ⊢
      exact (show ∀ n ∈ (10 : ℕ).divisors, n ≠ 10 → n ≤ 10 / 2 by decide) _
        (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hne
    · rw [hd] at hdiv hne ⊢
      exact (show ∀ n ∈ (12 : ℕ).divisors, n ≠ 12 → n ≤ 12 / 2 by decide) _
        (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hne
  exact hsmall (hfac.trans (Nat.factorial_dvd_factorial he))

private theorem exists_five_cycle_of_full_sylow {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 5 ≤ Fintype.card X) (P : Sylow 5 (Perm X)) :
    ∃ g ∈ (P : Subgroup (Perm X)), g.cycleType = {5} := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨s, hs⟩ := (Perm.exists_with_cycleType_iff X (m := {5})).mpr (by simpa using hX)
  have hos : orderOf s = 5 := by rw [← Perm.lcm_cycleType, hs, Multiset.lcm_singleton, normalize_eq]
  have hp : IsPGroup 5 (zpowers s) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hos, pow_one])
  obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (Perm X) Q P
  refine ⟨MulAut.conj u s, ?_, ?_⟩
  · have hmem : s ∈ (Q : Subgroup (Perm X)) := hQ (Subgroup.mem_zpowers _)
    change MulAut.conj u s ∈ (P : Set (Perm X))
    rw [← hu, Sylow.coe_smul]
    exact Set.smul_mem_smul_set hmem
  · have hconj : IsConj s (MulAut.conj u s) := isConj_iff.mpr ⟨u, rfl⟩
    exact (Perm.isConj_iff_cycleType_eq.mp hconj).symm.trans hs

/-- In either degree the ambient Sylow five group has order 25. A five-cycle
in a primitive group forces transitivity on ordered four-tuples, which
already outnumber the 3600 elements of the group. -/
theorem order3600_not_preprimitive_range {G X : Type*} [Group G] [Finite G]
    [Fintype X] [DecidableEq X] (hG : Nat.card G = 3600)
    (hd : Nat.card X = 10 ∨ Nat.card X = 12) (f : G →* Perm X) (hf : Function.Injective f)
    (hprim : IsPreprimitive f.range X) : False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  let R := P.toSubgroup.map f
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 144) hG (by decide)).1
  have hcard : Nat.card R = 25 := (Subgroup.card_map_of_injective hf).trans hP
  have hfull : Nat.card R = 5 ^ (Nat.card (Perm X)).factorization 5 := by
    rw [hcard, Nat.card_perm]
    rcases hd with hd | hd <;> rw [hd] <;> decide +kernel
  obtain ⟨g, hg, hc⟩ := exists_five_cycle_of_full_sylow
    (by rw [← Nat.card_eq_fintype_card]; omega : 5 ≤ Fintype.card X) (Sylow.ofCard R hfull)
  have hg' : g ∈ f.range := (Subgroup.map_le_range _ _) hg
  have hs : g.support.card = 5 := by rw [← Perm.sum_cycleType, hc, Multiset.sum_singleton]
  have hcycle : g.IsCycle := Perm.card_cycleType_eq_one.mp (by simp [hc])
  let n := Nat.card X - 6
  have hn : Nat.card X = n + 6 := by dsimp [n]; omega
  have hsc : Set.ncard ((g.support)ᶜ : Set X) = n + 1 := by
    have h := Set.ncard_add_ncard_compl (g.support : Set X)
    rw [Set.ncard_coe_finset, hs] at h
    omega
  let hmult : IsMultiplyPreprimitive f.range X (n + 2) := by
    apply hprim.isMultiplyPreprimitive hsc (by omega)
    have := Perm.isPretransitive_of_isCycle_mem hcycle hg'
    apply IsPreprimitive.of_prime_card
    convert Nat.prime_five
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hs]
    apply congr_arg
    ext y
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  let : IsMultiplyPretransitive f.range X (n + 2) :=
    IsMultiplyPreprimitive.isMultiplyPretransitive ..
  let : IsMultiplyPretransitive f.range X 4 :=
    isMultiplyPretransitive_of_le (n := n + 2) (by omega) (by omega)
  have he : Nonempty (Fin 4 ↪ X) := Function.Embedding.nonempty_iff_card_le.mpr
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega)
  let t := he.some
  have hle := Nat.card_le_card_of_surjective (fun g : f.range => g • t)
    (fun y => exists_smul_eq f.range t y)
  rw [Nat.card_eq_fintype_card (α := Fin 4 ↪ X), Fintype.card_embedding_eq, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, ← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, hG] at hle
  rcases hd with hd | hd <;> rw [hd] at hle <;> norm_num [Nat.descFactorial] at hle

end Erdos1160
