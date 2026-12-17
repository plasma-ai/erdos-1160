module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Subgroup.Centralizer

import Erdos1160.OrderOneHundredFiftySplit
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Sylow five subgroups of groups of order 1,800

If there are thirty-six Sylow five subgroups, Burnside's orbit count forces
two of them to intersect nontrivially. The centralizer of a shared element
has order 300, 900 or 1,800.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1160

private theorem sylow_five_count_cases {n : ℕ} (hd : n ∣ 72) (hm : n ≡ 1 [MOD 5]) :
    n = 1 ∨ n = 6 ∨ n = 36 := by
  have hcases : ∀ d : Fin 73, d.val ∣ 72 → d.val ≡ 1 [MOD 5] →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 36 := by
    decide +kernel
  exact hcases ⟨n, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm

/-- A group of order 1,800 has one, six or thirty-six Sylow five subgroups. -/
theorem order1800_sylow_five_count_cases {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 1800) :
    Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨ Nat.card (Sylow 5 G) = 36 := by
  let P : Sylow 5 G := Classical.choice inferInstance
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 72) hG (by decide)).2
  exact sylow_five_count_cases (hi ▸ P.card_dvd_index) (card_sylow_modEq_one 5 G)

/-- Among thirty-six Sylow five subgroups, two share a nonidentity element. -/
theorem exists_order1800_sylow_five_overlap {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 1800) (hs : Nat.card (Sylow 5 G) = 36) :
    ∃ (P Q : Sylow 5 G) (x : G), P ≠ Q ∧ x ≠ 1 ∧ x ∈ P ∧ x ∈ Q := by
  classical
  by_contra h
  let P : Sylow 5 G := Classical.choice inferInstance
  let : MulAction P (Sylow 5 G) := MulAction.compHom _ (P : Subgroup G).subtype
  let : Fintype P := Fintype.ofFinite P
  let : ∀ w : P, Fintype (MulAction.fixedBy (Sylow 5 G) w) := fun _ => Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient P (Sylow 5 G)) := Fintype.ofFinite _
  have hfix (w : P) (hw : w ≠ 1) : MulAction.fixedBy (Sylow 5 G) w = {P} := by
    ext Q
    rw [MulAction.mem_fixedBy, Set.mem_singleton_iff]
    change (w : G) • Q = Q ↔ Q = P
    constructor
    · intro hQ
      by_contra hQP
      have hmem : (w : G) ∈ (P : Subgroup G) ⊓ Subgroup.normalizer (Q : Set G) :=
        ⟨w.property, Sylow.smul_eq_iff_mem_normalizer.mp hQ⟩
      rw [P.isPGroup'.inf_normalizer_sylow Q] at hmem
      exact h ⟨P, Q, w, fun he => hQP he.symm, fun he => hw (Subtype.ext he), hmem.1, hmem.2⟩
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (P.le_normalizer w.property)
  have hfixed (w : P) (hw : w ≠ 1) : Fintype.card (MulAction.fixedBy (Sylow 5 G) w) = 1 := by
    rw [Fintype.card_eq_nat_card, hfix w hw, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hone : Fintype.card (MulAction.fixedBy (Sylow 5 G) (1 : P)) = 36 := by
    rw [Fintype.card_eq_nat_card, MulAction.fixedBy_one_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, hs]
  have hcard : Nat.card P = 25 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 72) hG (by decide)).1
  have hP : Fintype.card P = 25 := Fintype.card_eq_nat_card.trans hcard
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := P) (X := Sylow 5 G)
  have hsplit : (∑ w : P, Fintype.card (MulAction.fixedBy (Sylow 5 G) w)) =
      (∑ w ∈ (Finset.univ : Finset P).erase 1, Fintype.card (MulAction.fixedBy (Sylow 5 G) w)) + 36 := by
    rw [← hone]
    exact (Finset.sum_erase_add (Finset.univ : Finset P)
      (fun w => Fintype.card (MulAction.fixedBy (Sylow 5 G) w)) (Finset.mem_univ (1 : P))).symm
  rw [hsplit, hP] at hsum
  have hrest : ∑ w ∈ (Finset.univ : Finset P).erase 1,
      Fintype.card (MulAction.fixedBy (Sylow 5 G) w) = 24 := by
    calc
      _ = ∑ w ∈ (Finset.univ : Finset P).erase 1, (1 : ℕ) :=
        Finset.sum_congr rfl (fun w hw => hfixed w (Finset.mem_erase.mp hw).1)
      _ = 24 := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : P)),
          Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, Nat.mul_one]
        exact congrArg (fun n : ℕ => n - 1) hcard
  rw [hrest] at hsum
  omega

/-- A shared element of distinct Sylow five subgroups has a centralizer
of order 300, 900 or 1,800 when there are thirty-six Sylow five subgroups. -/
theorem order1800_overlap_centralizer_card_cases {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (hG : Nat.card G = 1800) (hs : Nat.card (Sylow 5 G) = 36)
    {P Q : Sylow 5 G} (hPQ : P ≠ Q) {x : G} (hxP : x ∈ P) (hxQ : x ∈ Q) :
    let C := Subgroup.centralizer ({x} : Set G)
    Nat.card C = 300 ∨ Nat.card C = 900 ∨ Nat.card C = 1800 := by
  classical
  let C := Subgroup.centralizer ({x} : Set G)
  change Nat.card C = 300 ∨ Nat.card C = 900 ∨ Nat.card C = 1800
  have hSinfo (S : Sylow 5 G) : Nat.card S = 25 ∧ S.index = 72 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 72) hG (by decide)
  have hle (S : Sylow 5 G) (hxS : x ∈ S) : (S : Subgroup G) ≤ C := by
    have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hSinfo S).1
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg (fun z : S => (z : G)) (hcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hxS⟩))
  let R := P.subtype (hle P hxP)
  let T := Q.subtype (hle Q hxQ)
  have hRT : R ≠ T := fun he => hPQ (Sylow.subtype_injective he)
  have hR : Nat.card R = 25 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle P hxP)).toEquiv).trans (hSinfo P).1
  have hRi : R.index ∣ 72 := by
    rw [← (hSinfo P).2]
    exact Subgroup.relIndex_dvd_index_of_le (hle P hxP)
  have hCD := sylow_five_count_cases (R.card_dvd_index.trans hRi) (card_sylow_modEq_one 5 C)
  have hCpos : 1 < Nat.card (Sylow 5 C) := Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨R, T, hRT⟩⟩
  have hCS := hCD.resolve_left (by omega)
  let H := Subgroup.normalizer (P : Set G)
  have hH : Nat.card H = 50 := by
    have he := H.card_mul_index
    rw [show H.index = 36 from P.card_eq_index_normalizer.symm.trans hs, hG] at he
    omega
  let K := Subgroup.normalizer (R : Set C)
  have hKdef : K = H.subgroupOf C := (Subgroup.subgroupOf_normalizer_eq (hle P hxP)).symm
  have hKd : Nat.card K ∣ 50 := by
    rw [hKdef, ← hH]
    exact Subgroup.card_comap_dvd_of_injective H C.subtype C.subtype_injective
  have hK25 : 25 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le R.le_normalizer
  have hKcases : Nat.card K = 25 ∨ Nat.card K = 50 := by
    have htest : ∀ k : Fin 51, 25 ∣ k.val → k.val ∣ 50 → k.val = 25 ∨ k.val = 50 := by
      decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKd)⟩ hK25 hKd
  have hCK := K.card_mul_index
  rw [show K.index = Nat.card (Sylow 5 C) from R.card_eq_index_normalizer.symm] at hCK
  have hCcases : Nat.card C = 150 ∨ Nat.card C = 300 ∨ Nat.card C = 900 ∨ Nat.card C = 1800 := by
    rcases hKcases with h25 | h50
    · rw [h25] at hCK
      rcases hCS with h6 | h36
      · rw [h6] at hCK
        exact Or.inl hCK.symm
      · rw [h36] at hCK
        exact Or.inr (Or.inr (Or.inl hCK.symm))
    · rw [h50] at hCK
      rcases hCS with h6 | h36
      · rw [h6] at hCK
        exact Or.inr (Or.inl hCK.symm)
      · rw [h36] at hCK
        exact Or.inr (Or.inr (Or.inr hCK.symm))
  refine hCcases.resolve_left fun hC150 => ?_
  obtain ⟨N, hNn, hN⟩ := exists_normal_twenty_five_of_card_one_hundred_fifty hC150
  have hN' : Nat.card N = 5 ^ (Nat.card C).factorization 5 := by
    rw [hN, hC150]
    decide +kernel
  let U : Sylow 5 C := Sylow.ofCard N hN'
  let : Unique (Sylow 5 C) := U.unique_of_normal hNn
  exact hRT (Subsingleton.elim _ _)

end Erdos1160

/-- info: 'Erdos1160.order1800_sylow_five_count_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1800_sylow_five_count_cases

/-- info: 'Erdos1160.exists_order1800_sylow_five_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order1800_sylow_five_overlap

/-- info: 'Erdos1160.order1800_overlap_centralizer_card_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1800_overlap_centralizer_card_cases
