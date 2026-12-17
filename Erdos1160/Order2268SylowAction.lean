module

public import Erdos1160.SylowCore
import all Erdos1160.OrderSevenHundredFiftySixSharedOrbit
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The primitive Sylow action at order 2268

A simple group of order 2268 has a maximal Sylow three subgroup. Its
nontrivial suborbits have length nine or 27 and their stabilizers are
nonnormal subgroups of order nine or three.
-/

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- Every proper subgroup of a simple group of order 2268 has index at least nine. -/
theorem order2268_simple_index_ge_nine (hG : Nat.card G = 2268)
    (H : Subgroup G) (hH : H ≠ ⊤) : 9 ≤ H.index := by
  by_contra! hi
  have hcore : H.normalCore = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    fun h => hH (top_le_iff.mp (h ▸ H.normalCore_le))
  have hd := H.index_normalCore_dvd_factorial_index
  rw [hcore, Subgroup.index_bot, hG] at hd
  have htest : ∀ i : Fin 9, ¬ 2268 ∣ (i : ℕ).factorial := by decide +kernel
  exact htest ⟨H.index, hi⟩ hd

private theorem card_le_two_hundred_fifty_two_order2268 (hG : Nat.card G = 2268)
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card H ≤ 252 := by
  have h := Nat.mul_le_mul_left (Nat.card H) (order2268_simple_index_ge_nine hG H hH)
  rw [H.card_mul_index, hG] at h
  omega

omit [Finite G] in
private theorem simple_proper_normalizer_of_card_order2268 (hG : Nat.card G = 2268)
    (R : Subgroup G) (hR : 1 < Nat.card R) (hR' : Nat.card R < 2268) :
    Subgroup.normalizer (R : Set G) ≠ ⊤ := by
  intro h
  let : R.Normal := Subgroup.normalizer_eq_top_iff.mp h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with h | h
  · rw [h, Subgroup.card_bot] at hR
    omega
  · rw [h, Subgroup.card_top, hG] at hR'
    omega

section Three

variable [Fact (Nat.Prime 3)]

omit [IsSimpleGroup G] in
/-- A Sylow three subgroup at order 2268 has cardinality 81. -/
theorem order2268_sylow_three_card (hG : Nat.card G = 2268) (P : Sylow 3 G) :
    Nat.card P = 81 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 28) hG (by decide)).1

/-- There are 28 Sylow three subgroups in the simple order-2268 case. -/
theorem order2268_card_sylow_three (hG : Nat.card G = 2268) :
    Nat.card (Sylow 3 G) = 28 := by
  let P : Sylow 3 G := default
  have hd : Nat.card (Sylow 3 G) ∣ 28 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 28) hG (by decide)).2 ▸
      P.card_dvd_index
  have hneq := simple_proper_normalizer_of_card_order2268 hG P
    (by rw [order2268_sylow_three_card hG P]; decide)
    (by rw [order2268_sylow_three_card hG P]; decide)
  have hi := order2268_simple_index_ge_nine hG (Subgroup.normalizer (P : Set G)) hneq
  have hi' := hi.trans_eq P.card_eq_index_normalizer.symm
  have htest : ∀ i : Fin 29, 9 ≤ (i : ℕ) → (i : ℕ) ∣ 28 →
      (i : ℕ) ≡ 1 [MOD 3] → (i : ℕ) = 28 := by
    decide +kernel
  exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hi' hd (card_sylow_modEq_one 3 G)

/-- At order 2268 a Sylow three subgroup is self-normalizing in a simple group. -/
theorem order2268_three_normalizer_eq (hG : Nat.card G = 2268) (P : Sylow 3 G) :
    Subgroup.normalizer (P : Set G) = (P : Subgroup G) := by
  let N := Subgroup.normalizer (P : Set G)
  have h : Nat.card N * N.index = Nat.card G := N.card_mul_index
  rw [show N.index = 28 from P.card_eq_index_normalizer.symm.trans (order2268_card_sylow_three hG), hG] at h
  have hN : Nat.card N = 81 := by omega
  exact (Subgroup.eq_of_le_of_card_ge P.le_normalizer
    (hN.trans (order2268_sylow_three_card hG P).symm).le).symm

private theorem order2268_distinct_sylow_three_not_le_proper (hG : Nat.card G = 2268)
    {M : Subgroup G} (hM : M ≠ ⊤) {P Q : Sylow 3 G}
    (hPM : (P : Subgroup G) ≤ M) (hQM : (Q : Subgroup G) ≤ M) :
    P = Q := by
  let P' := P.subtype hPM
  let Q' := Q.subtype hQM
  have hP' : Nat.card P' = 81 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM).toEquiv).trans
      (order2268_sylow_three_card hG P)
  have hupper := card_le_two_hundred_fifty_two_order2268 hG M hM
  have hprod := P'.card_mul_index
  rw [hP'] at hprod
  have hidx : P'.index ≤ 3 := by omega
  have hpos : 0 < P'.index := Nat.pos_of_ne_zero P'.index_ne_zero_of_finite
  have hcount := (Nat.le_of_dvd hpos P'.card_dvd_index).trans hidx
  have hmod := card_sylow_modEq_one 3 M
  change Nat.card (Sylow 3 M) % 3 = 1 at hmod
  have h1 : Nat.card (Sylow 3 M) = 1 := by omega
  let : Subsingleton (Sylow 3 M) := Finite.card_le_one_iff_subsingleton.mp h1.le
  exact Sylow.subtype_injective (Subsingleton.elim P' Q')

/-- A proper subgroup containing a Sylow three subgroup equals it. -/
theorem order2268_sylow_three_maximal (hG : Nat.card G = 2268) (P : Sylow 3 G)
    (M : Subgroup G) (hPM : P.toSubgroup ≤ M) (hM : M ≠ ⊤) : M = P.toSubgroup := by
  apply le_antisymm _ hPM
  intro g hg
  have hgP : (g • P : Sylow 3 G).toSubgroup ≤ M := Sylow.smul_le hPM (⟨g, hg⟩ : M)
  have he : g • P = P := order2268_distinct_sylow_three_not_le_proper hG hM hgP hPM
  have hh := Sylow.smul_eq_iff_mem_normalizer.mp he
  rwa [order2268_three_normalizer_eq hG P] at hh

/-- An involution together with the Sylow three subgroup generates the group. -/
theorem order2268_sylow_sup_involution (hG : Nat.card G = 2268) (P : Sylow 3 G) {t : G}
    (ht : orderOf t = 2) : P.toSubgroup ⊔ zpowers t = ⊤ := by
  by_contra hn
  have he := order2268_sylow_three_maximal hG P _ le_sup_left hn
  have hm : t ∈ P.toSubgroup := he ▸
    (show t ∈ P.toSubgroup ⊔ zpowers t from (show zpowers t ≤ P.toSubgroup ⊔ zpowers t from le_sup_right) (mem_zpowers t))
  have hd := P.toSubgroup.orderOf_dvd_natCard hm
  rw [ht, order2268_sylow_three_card hG P] at hd
  exact (by decide : ¬ 2 ∣ 81) hd

/-- Each stabilizer in a nontrivial suborbit is nonnormal and has the
order paired with its orbit length. -/
theorem order2268_suborbit (hG : Nat.card G = 2268) (P Q : Sylow 3 G) (hne : P ≠ Q) :
    let R := P.toSubgroup ⊓ Q.toSubgroup
    ¬ (R.subgroupOf P.toSubgroup).Normal ∧
    ((Nat.card (orbit P.toSubgroup Q) = 9 ∧ Nat.card R = 9) ∨
     (Nat.card (orbit P.toSubgroup Q) = 27 ∧ Nat.card R = 3)) := by
  let R := P.toSubgroup ⊓ Q.toSubgroup
  change ¬ (R.subgroupOf P.toSubgroup).Normal ∧ _
  have hprod := sylow_three_orbit_mul_inf_card756 P Q (order2268_three_normalizer_eq hG Q)
  change Nat.card (orbit P.toSubgroup Q) * Nat.card R = Nat.card P at hprod
  rw [order2268_sylow_three_card hG P] at hprod
  have hle : Nat.card (orbit P.toSubgroup Q) ≤ 28 :=
    (Nat.card_le_card_of_injective (fun x : orbit P.toSubgroup Q => x.val) Subtype.val_injective).trans_eq
      (order2268_card_sylow_three hG)
  have hRpos : 1 < Nat.card R := by
    by_contra! hh
    have h0 := Nat.card_pos (α := R)
    have hone : Nat.card R = 1 := by omega
    rw [hone, Nat.mul_one] at hprod
    omega
  have hRP : R ≤ P.toSubgroup := inf_le_left
  have hRQ : R ≤ Q.toSubgroup := inf_le_right
  have hQP : ¬ Q.toSubgroup ≤ P.toSubgroup := by
    intro hh
    exact hne (Sylow.ext (Q.is_maximal' P.isPGroup' hh))
  have hnorm : ¬ (R.subgroupOf P.toSubgroup).Normal := by
    intro hr
    have hleN := (normal_subgroupOf_iff_le_normalizer hRP).mp hr
    have hRle := (card_le_of_le hRP).trans_eq (order2268_sylow_three_card hG P)
    have hN := order2268_sylow_three_maximal hG P _ hleN
      (simple_proper_normalizer_of_card_order2268 hG R hRpos (by omega))
    let U := R.subgroupOf Q.toSubgroup
    let : Group.IsNilpotent Q := Q.isPGroup'.isNilpotent
    have hu : normalizer (U : Set Q) = U := by
      rw [← subgroupOf_normalizer_eq hRQ, hN]
      apply le_antisymm
      · intro x hx
        exact ⟨hx, x.property⟩
      · exact subgroupOf_mono _ hRP
    have ht := normalizerCondition_iff_only_full_group_self_normalizing.mp
      (Group.normalizerCondition_of_isNilpotent (G := Q)) U hu
    exact hQP ((subgroupOf_eq_top.mp ht).trans hRP)
  refine ⟨hnorm, ?_⟩
  have hd : Nat.card R ∣ 81 := (order2268_sylow_three_card hG P) ▸ card_dvd_of_le hRP
  have hc : ∀ i ∈ (81 : ℕ).divisors, 1 < i → i = 3 ∨ i = 9 ∨ i = 27 ∨ i = 81 := by
    decide +kernel
  rcases hc _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hRpos with he | he | he | he
  · exact Or.inr ⟨by rw [he] at hprod; omega, he⟩
  · exact Or.inl ⟨by rw [he] at hprod; omega, he⟩
  · have hi : (R.subgroupOf P.toSubgroup).index = (Nat.card P).minFac := by
      rw [index_eq_card_div, Nat.card_congr (subgroupOfEquivOfLe hRP).toEquiv, he,
        order2268_sylow_three_card hG P]
      decide +kernel
    exact (hnorm (normal_of_index_eq_minFac_card hi)).elim
  · have heP := eq_of_le_of_card_ge hRP (by rw [he, order2268_sylow_three_card hG P])
    have heQ := eq_of_le_of_card_ge hRQ (by rw [he, order2268_sylow_three_card hG Q])
    exact (hne (Sylow.ext (heP.symm.trans heQ))).elim

end Three
end Erdos1160

/-- info: 'Erdos1160.order2268_suborbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2268_suborbit
