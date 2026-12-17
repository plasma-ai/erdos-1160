module

public import Erdos1160.OrderEight
public import Mathlib.GroupTheory.Rank

/-!
# Generators for groups of order eight

An element with nontrivial square either generates the group or generates
a cyclic subgroup of index two. In the latter case, one more element
generates the whole group together with that cyclic subgroup.
-/

@[expose] public section

namespace Erdos1160

local instance : DecidableEq (Multiplicative (ZMod 8)) := inferInstanceAs (DecidableEq (ZMod 8))

local instance : DecidableEq (Multiplicative (ZMod 4 × ZMod 2)) :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem rank_le_two_of_order_eight_of_square_ne_one {Q : Type*}
    [Group Q] [Finite Q] (hQ : Nat.card Q = 8) {a : Q} (ha : a ^ 2 ≠ 1) :
    Group.rank Q ≤ 2 := by
  classical
  have hd : orderOf a ∣ 8 := hQ ▸ orderOf_dvd_natCard a
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hn : ¬ orderOf a ∣ 2 := ha ∘ orderOf_dvd_iff_pow_eq_one.mp
  have ho : orderOf a = 4 ∨ orderOf a = 8 := by
    interval_cases h : orderOf a <;> norm_num at *
  let H := Subgroup.zpowers a
  rcases ho with ho | ho
  · have hidx : H.index = 2 := by
      have hH : Nat.card H = 4 := (Nat.card_zpowers a).trans ho
      have h := H.card_mul_index
      rw [hH, hQ] at h
      omega
    obtain ⟨b, _, hcover⟩ := H.index_eq_two_iff_exists_notMem_and'.mp hidx
    let s : Finset Q := {a, b}
    let K := Subgroup.closure (s : Set Q)
    have haK : a ∈ K := Subgroup.subset_closure (show a ∈ (s : Set Q) from by simp [s])
    have hbK : b ∈ K := Subgroup.subset_closure (show b ∈ (s : Set Q) from by simp [s])
    have hHK : H ≤ K := Subgroup.zpowers_le.mpr haK
    have htop : K = ⊤ := eq_top_iff.mpr fun y _ => by
      rcases hcover y with hy | hy
      · exact (K.mul_mem_cancel_left hbK).mp (hHK hy)
      · exact hHK hy
    exact (Group.rank_le htop).trans Finset.card_le_two
  · have ht : H = ⊤ := H.eq_top_of_card_eq ((Nat.card_zpowers a).trans (ho.trans hQ.symm))
    have htop : Subgroup.closure (↑({a} : Finset Q) : Set Q) = ⊤ := by
      rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]
      exact ht
    exact (Group.rank_le htop).trans (by simp)

/-- Every group of order eight has at most two generators or is elementary abelian. -/
theorem rank_le_two_or_mulEquiv_elementary_eight (Q : Type*) [Group Q] [Finite Q]
    (hQ : Nat.card Q = 8) :
    Group.rank Q ≤ 2 ∨ Nonempty (Q ≃* Multiplicative (Fin 3 → ZMod 2)) := by
  have hRank {P : Type} [Group P] (e : Q ≃* P) (a : P) (ha : a ^ 2 ≠ 1) :
      Group.rank Q ≤ 2 := by
    apply rank_le_two_of_order_eight_of_square_ne_one hQ (a := e.symm a)
    intro h
    apply ha
    simpa only [map_pow, map_one, e.apply_symm_apply] using congrArg e h
  let e₀ : Q ≃ Fin 8 := (Finite.equivFin Q).trans (finCongr hQ)
  let groupF := e₀.symm.group
  let : Mul (Fin 8) := e₀.symm.mul
  let f := e₀.symm.mulEquiv.symm
  rcases @order_eight_models (Fin 8) groupF inferInstance (Nat.card_fin 8) with h | h | h | h | h <;>
    obtain ⟨e⟩ := h
  · exact Or.inl (hRank (f.trans e) (Multiplicative.ofAdd (1 : ZMod 8)) (by decide +kernel))
  · exact Or.inl (hRank (f.trans e) (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2)))
      (by decide +kernel))
  · exact Or.inr ⟨f.trans e⟩
  · exact Or.inl (hRank (f.trans e) (DihedralGroup.r 1) (by decide +kernel))
  · exact Or.inl (hRank (f.trans e) (QuaternionGroup.a 1) (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.rank_le_two_or_mulEquiv_elementary_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_le_two_or_mulEquiv_elementary_eight
