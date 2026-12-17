module

public import Erdos1160.OddExtensionFibers

import all Erdos1160.SolvableNormalElementary
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Minimal normal subgroups inside solvable normal subgroups

Minimizing the order gives a minimal normal subgroup of the ambient group.
Its characteristic subgroups lift to ambient normal subgroups. Solvability
and the prime torsion subgroup then give elementary abelian coordinates.
-/

@[expose] public section

namespace Erdos1160

/-- A nontrivial solvable normal subgroup contains a minimal ambient normal
subgroup with nontrivial elementary abelian coordinates. -/
theorem exists_minimal_normal_elementary_abelian {E : Type*} [Group E] [Finite E]
    (K : Subgroup E) [K.Normal] [Group.IsSolvable K] (hK : K ≠ ⊥) :
    ∃ (N : Subgroup E) (p r : ℕ), N.Normal ∧ N ≤ K ∧ N ≠ ⊥ ∧
      (∀ M : Subgroup E, M.Normal → M ≤ N → M = ⊥ ∨ M = N) ∧
      p.Prime ∧ 0 < r ∧ Nat.card N = p ^ r ∧ Nonempty (N ≃* ElementaryAbelianCoordinates p r) := by
  classical
  let admissible (n : ℕ) : Prop :=
    ∃ N : Subgroup E, N.Normal ∧ N ≤ K ∧ N ≠ ⊥ ∧ Nat.card N = n
  have hex : ∃ n, admissible n := ⟨Nat.card K, K, inferInstance, le_rfl, hK, rfl⟩
  obtain ⟨N, hNnormal, hNK, hNne, hNcard⟩ := Nat.find_spec hex
  let : N.Normal := hNnormal
  let : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hNne
  let : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hNK) (Subgroup.inclusion_injective hNK)
  have hmin (M : Subgroup E) (hMnormal : M.Normal) (hMN : M ≤ N) :
      M = ⊥ ∨ M = N := by
    by_cases hM : M = ⊥
    · exact Or.inl hM
    have hcard : Nat.find hex ≤ Nat.card M :=
      Nat.find_min' hex ⟨M, hMnormal, hMN.trans hNK, hM, rfl⟩
    exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN (hNcard.trans_le hcard))
  have hchar (A : Subgroup N) [A.Characteristic] : A = ⊥ ∨ A = ⊤ := by
    by_cases hA : A = ⊥
    · exact Or.inl hA
    have hAmap : A.map N.subtype ≠ ⊥ := by
      exact fun h => hA ((Subgroup.map_eq_bot_iff_of_injective A N.subtype_injective).mp h)
    have hAN := (hmin (A.map N.subtype) inferInstance (Subgroup.map_subtype_le A)).resolve_left hAmap
    right
    apply Subgroup.map_injective N.subtype_injective
    rw [Subgroup.map_top, Subgroup.range_subtype]
    exact hAN
  have hderived : commutator N = ⊥ := (hchar (commutator N)).resolve_right
    (Group.IsSolvable.commutator_lt_top_of_nontrivial N).ne
  let : IsMulCommutative N := (commutator_eq_bot_iff N).mp hderived
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
  have hcard : 1 < Nat.card N := (N.one_lt_card_iff_ne_bot).mpr hNne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpdvd
  let T := (powMonoidHom p : N →* N).ker
  let : T.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun e y hy => by
    change e y ^ p = 1
    change y ^ p = 1 at hy
    rw [← map_pow, hy, map_one]
  have hxT : x ∈ T := by
    change x ^ p = 1
    rw [← hx, pow_orderOf_eq_one]
  have hTne : T ≠ ⊥ := by
    intro h
    rw [h, Subgroup.mem_bot] at hxT
    rw [hxT, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hT : T = ⊤ := (hchar T).resolve_left hTne
  have hpow (y : N) : y ^ p = 1 := show y ∈ T from hT.symm ▸ Subgroup.mem_top y
  obtain ⟨r, hr, ⟨e⟩⟩ := finite_commGroup_mulEquiv_elementary p hpow
  have hc : Nat.card N = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
      Nat.card_fin, Nat.card_zmod]
  exact ⟨N, p, r, hNnormal, hNK, hNne, hmin, hp, hr, hc, ⟨e⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_minimal_normal_elementary_abelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_minimal_normal_elementary_abelian
