module

public import Erdos1160.OrderThirtyTwoFrattiniInverters
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Generating pairs for rank-two rotations

The order-three action on a binary Frattini quotient of order four fixes
only the identity. Every nonidentity coset and its rotate generate the
quotient, so their lifts generate the group.
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem fixed_eq_one_of_ternary_card_four {Q : Type*} [Group Q] [Finite Q]
    (hQ : Nat.card Q = 4) (a : MulAut Q) (ha : a ^ 3 = 1) (hne : a ≠ 1) {x : Q}
    (hx : a x = x) : x = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := Subgroup.zpowers a
  have hA : IsPGroup 3 A := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one ha)
  let F := a.toMonoidHom.eqLocus (MonoidHom.id Q)
  let e : fixedPoints A Q ≃ F := Equiv.subtypeEquivRight fun y => by
    change (∀ b : A, (b : MulAut Q) y = y) ↔ a y = y
    constructor
    · intro hy
      exact hy ⟨a, Subgroup.mem_zpowers a⟩
    · intro hy b
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp b.property
      rw [← hi]
      exact mem_fixedBy_zpow (show y ∈ fixedBy Q a from hy) i
  have hmod := hA.card_modEq_card_fixedPoints Q
  rw [Nat.card_congr e, hQ] at hmod
  have hle : Nat.card F ≤ 4 := F.card_le_card_group.trans_eq hQ
  have hn : Nat.card F ≠ 4 := by
    intro h
    have htop : F = ⊤ := F.card_eq_iff_eq_top.mp (h.trans hQ.symm)
    apply hne
    apply MulEquiv.ext
    intro y
    exact show y ∈ F from htop ▸ Subgroup.mem_top y
  change 4 % 3 = Nat.card F % 3 at hmod
  have hcard : Nat.card F ≤ 1 := by omega
  let : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp hcard
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : F) 1)

private theorem closure_pair_eq_top_of_card_four {Q : Type*} [Group Q] [Finite Q]
    (hQ : Nat.card Q = 4) {x y : Q} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    Subgroup.closure ({x, y} : Set Q) = ⊤ := by
  let H := Subgroup.closure ({x, y} : Set Q)
  have hsub : ({1, x, y} : Set Q) ⊆ H := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact H.one_mem
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  have h3 : 3 ≤ Nat.card H := by
    have hnot : (1 : Q) ∉ ({x, y} : Set Q) := by simp [hx.symm, hy.symm]
    have hn : ({1, x, y} : Set Q).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem hnot, Set.ncard_pair hxy]
    change 3 ≤ Nat.card (H : Set Q)
    rw [← hn, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub
  have hd : Nat.card H ∣ 4 := by
    rw [← hQ]
    exact Subgroup.card_subgroup_dvd_card H
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
  have hcard : Nat.card H = 4 := by
    have h : Nat.card H ≠ 3 := by
      intro h
      rw [h] at hd
      exact (by decide : ¬ 3 ∣ 4) hd
    omega
  exact H.card_eq_iff_eq_top.mp (hcard.trans hQ.symm)

private theorem card_rank_two_frattini_quotient {K : Type*} [Group K] [Finite K]
    (hK : IsPGroup 2 K) (hr : Group.rank K = 2) :
    Nat.card (K ⧸ frattini K) = 4 := by
  rw [card_frattini_quotient_two_pow_rank hK, hr]
  decide

/-- An order-three automorphism of a rank-two finite two-group fixes only
the identity coset of its Frattini quotient. -/
theorem frattini_rank_two_ternary_fixed_eq_one {K : Type*} [Group K] [Finite K]
    (hK : IsPGroup 2 K) (hr : Group.rank K = 2) (a : MulAut K) (ha : orderOf a = 3)
    {x : K ⧸ frattini K} (hx : frattiniQuotientMulAut K a x = x) : x = 1 := by
  have hQ := card_rank_two_frattini_quotient hK hr
  have hcube : (frattiniQuotientMulAut K a) ^ 3 = 1 := by
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  exact fixed_eq_one_of_ternary_card_four hQ _ hcube (frattini_order_three_ne_one hK a ha) hx

/-- A rank-two binary Frattini quotient has three nonidentity cosets. -/
theorem card_frattini_rank_two_nonidentity {K : Type*} [Group K] [Finite K]
    (hK : IsPGroup 2 K) (hr : Group.rank K = 2) :
    Nat.card {x : K ⧸ frattini K // x ≠ 1} = 3 := by
  have hQ := card_rank_two_frattini_quotient hK hr
  let U : Set (K ⧸ frattini K) := Set.univ
  have h := Set.ncard_sdiff_singleton_add_one (s := U) (a := 1) (by simp [U])
  have hu : U.ncard = 4 := by simpa [U] using hQ
  have hcard : Nat.card {x : K ⧸ frattini K // x ≠ 1} = (U \ {1}).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [U]))
  omega

/-- An element outside the Frattini subgroup and its rotate generate a
rank-two finite two-group. -/
theorem closure_pair_ternary_frattini_rank_two {K : Type*} [Group K] [Finite K]
    (hK : IsPGroup 2 K) (hr : Group.rank K = 2) (a : MulAut K) (ha : orderOf a = 3)
    {x : K} (hx : QuotientGroup.mk' (frattini K) x ≠ 1) :
    Subgroup.closure ({x, a x} : Set K) = ⊤ := by
  let q := QuotientGroup.mk' (frattini K)
  let b := frattiniQuotientMulAut K a
  have hab : q (a x) = b (q x) := rfl
  have hy : q (a x) ≠ 1 := by
    rw [hab, ← b.map_one]
    exact fun h => hx (b.injective h)
  have hxy : q x ≠ q (a x) := by
    intro he
    exact hx (frattini_rank_two_ternary_fixed_eq_one hK hr a ha (hab.symm.trans he.symm))
  have hQ := card_rank_two_frattini_quotient hK hr
  have hgen := closure_pair_eq_top_of_card_four hQ hx hy hxy
  apply frattini_nongenerating
  rw [sup_comm, ← QuotientGroup.comap_map_mk' (frattini K), MonoidHom.map_closure]
  have himage : q '' ({x, a x} : Set K) = {q x, q (a x)} := by simp
  change (Subgroup.closure (q '' ({x, a x} : Set K))).comap q = ⊤
  rw [himage, hgen, Subgroup.comap_top]

end Erdos1160

/-- info: 'Erdos1160.frattini_rank_two_ternary_fixed_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattini_rank_two_ternary_fixed_eq_one

/-- info: 'Erdos1160.card_frattini_rank_two_nonidentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_rank_two_nonidentity

/-- info: 'Erdos1160.closure_pair_ternary_frattini_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.closure_pair_ternary_frattini_rank_two
