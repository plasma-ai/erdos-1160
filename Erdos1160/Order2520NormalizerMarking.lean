module

public import Erdos1160.Order2520NormalizerPairModels
import Erdos1160.Order2520SevenOvergroups
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.BigOperators

/-!
# Standardizing the action on the 35 conjugate lines
-/

@[expose] public section

open Equiv MulAction Subgroup Finset

namespace Erdos1160.Order2520

private def rows (i : Fin 2) : ℕ := if i = 0 then 5 else 3

private def block (i : Fin 2) (x : Fin 35) : Fin (rows i) :=
  ⟨if i = 0 then x.val / 7 else min (x.val / 7) 2, by
    have hx := x.isLt
    dsimp [rows]
    split <;> omega⟩

private def tag (i : Fin 2) (x : Fin 35) : Fin 21 :=
  ⟨if i = 0 ∨ x.val / 7 < 2 then x.val % 7 else x.val - 14, by
    have hx := x.isLt
    split <;> omega⟩

private theorem base_tag : ∀ i (j : Fin (rows i)), ∃ x, block i x = j ∧ tag i x = 0 := by
  decide +kernel

private def carry (i : Fin 2) (a : Fin 21) (x : Fin 35) : Fin 21 :=
  if i = 0 ∨ (block i x).val < 2 then ⟨7 * (a.val / 7), by have := a.isLt; omega⟩ else 0

private theorem row_carry : ∀ i a x,
    block i (normalizerRow i a x) = block i x ∧
    (carry i a x = 0 ∨ ((i = 0 ∨ (block i x).val < 2) ∧ (carry i a x = 7 ∨ carry i a x = 14))) ∧
    orderTwentyOneMul 2 a (tag i x) = orderTwentyOneMul 2 (tag i (normalizerRow i a x)) (carry i a x) := by
  decide +kernel

private theorem equiv_of_representatives {N X : Type*} [Group N] [MulAction N X] [Finite X]
    (hX : Nat.card X = 35) (m : Fin 21 ≃ N) (h0 : m 0 = 1)
    (hm : ∀ a b, m (orderTwentyOneMul 2 a b) = m a * m b)
    (i : Fin 2) (z : Fin (rows i) → X)
    (hfix : ∀ j, (i = 0 ∨ j.val < 2) → m 7 • z j = z j)
    (hcov : ∀ x, ∃ j a, m a • z j = x) :
    ∃ e : Fin 35 ≃ X, ∀ a x, e (normalizerRow i a x) = m a • e x := by
  let f (x : Fin 35) := m (tag i x) • z (block i x)
  have h7 : m 7 * m 7 = m 14 := (hm 7 7).symm
  have he (a x) : f (normalizerRow i a x) = m a • f x := by
    obtain ⟨hb,hd,he⟩ := row_carry i a x
    generalize hdv : carry i a x = d at hd he
    have hd' : m d • z (block i x) = z (block i x) := by
      rcases hd with rfl | ⟨hs, rfl | rfl⟩
      · rw [h0,one_smul]
      · exact hfix _ hs
      · rw [← h7,mul_smul,hfix _ hs,hfix _ hs]
    change _ • z _ = m a • (m _ • z _)
    rw [hb, ← mul_smul, ← hm, he, hm, mul_smul, hd']
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨j,a,hy⟩ := hcov y
    obtain ⟨x,hb,ht⟩ := base_tag i j
    have hx : f x = z j := by simp [f,ht,hb,h0]
    exact ⟨normalizerRow i a x, (he a x).trans ((congrArg (m a • ·) hx).trans hy)⟩
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2
    ⟨hs, (Nat.card_fin 35).trans hX.symm⟩), he⟩

/-- Any marked order-21 action on 35 vertices having orbit lengths seven and 21
is one of the two explicit models. -/
theorem exists_normalizer_marking {N X : Type*} [Group N] [MulAction N X] [Finite X]
    (hX : Nat.card X = 35) (m : Fin 21 ≃ N) (h0 : m 0 = 1)
    (hm : ∀ a b, m (orderTwentyOneMul 2 a b) = m a * m b)
    (horb : ∀ o : orbitRel.Quotient N X, Nat.card o.orbit = 7 ∨ Nat.card o.orbit = 21) :
    ∃ (i : Fin 2) (e : Fin 35 ≃ X), ∀ a x, e (normalizerRow i a x) = m a • e x := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Ω := orbitRel.Quotient N X
  let : Fintype Ω := Fintype.ofFinite _
  let short (o : Ω) := Nat.card o.orbit = 7
  let S := {o : Ω // short o}
  let T := {o : Ω // ¬ short o}
  let C := zpowers (m 7)
  have h7 : m 7 * m 7 = m 14 := (hm 7 7).symm
  have h3 : (m 7)^3 = 1 := by
    rw [pow_succ,pow_two,h7,← hm]
    exact h0
  have hc : IsPGroup 3 C := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [pow_one, Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one h3)
  have hrep (o : Ω) : ∃ x : X, x ∈ o.orbit ∧ (short o → m 7 • x = x) := by
    by_cases hs : short o
    · have hmod := hc.card_modEq_card_fixedPoints o.orbit
      rw [show Nat.card o.orbit = 7 from hs] at hmod
      have hn : Nonempty (fixedPoints C o.orbit) := by
        apply Finite.card_pos_iff.mp
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h] at hmod
        exact (by decide : ¬ 7 ≡ 0 [MOD 3]) hmod
      obtain ⟨x⟩ := hn
      exact ⟨x.val.val,x.val.property,fun _ => congrArg Subtype.val
        ((mem_fixedPoints.mp x.property) (⟨m 7,mem_zpowers _⟩ : C))⟩
    · exact ⟨o.out,orbitRel.Quotient.mem_orbit.mpr (Quotient.out_eq' _),fun h => (hs h).elim⟩
  choose b hb hf using hrep
  have hr (x : X) : ∃ a, m a • b (Quotient.mk'' x) = x := by
    let o : Ω := Quotient.mk'' x
    have hx : x ∈ orbit N (b o) := by
      rw [← orbitRel.Quotient.orbit_eq_orbit_out o (fun j => orbitRel.Quotient.mem_orbit.mp (hb j))]
      exact orbitRel.Quotient.mem_orbit.mpr rfl
    obtain ⟨g,hg⟩ := hx
    exact ⟨m.symm g, by simpa only [m.apply_symm_apply] using hg⟩
  have hs (o : S) : Nat.card o.val.orbit = 7 := o.property
  have hl (o : T) : Nat.card o.val.orbit = 21 := (horb o.val).resolve_left o.property
  have count := Nat.card_congr (selfEquivSigmaOrbits' N X)
  rw [Nat.card_sigma,hX, ← Fintype.sum_subtype_add_sum_subtype short] at count
  change 35 = (∑ o : S, Nat.card o.val.orbit) + ∑ o : T, Nat.card o.val.orbit at count
  simp only [hs,hl,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card] at count
  by_cases hT : Nat.card T = 0
  · have hS : Nat.card S = 5 := by omega
    let eS := (Finite.equivFin S).trans (finCongr hS)
    have hAll (o : Ω) : short o := by
      by_contra h
      let : Nonempty T := ⟨⟨o,h⟩⟩
      have h := Nat.card_pos (α := T)
      omega
    refine ⟨0, equiv_of_representatives hX m h0 hm 0 (fun j => b (eS.symm j).val)
      (fun j _ => hf _ (eS.symm j).property) ?_⟩
    intro x
    let o : S := ⟨Quotient.mk'' x,hAll _⟩
    obtain ⟨a,ha⟩ := hr x
    exact ⟨eS o,a,by simpa [o] using ha⟩
  · have hS : Nat.card S = 2 := by omega
    have hT1 : Nat.card T = 1 := by omega
    let eS := (Finite.equivFin S).trans (finCongr hS)
    let eT := (Finite.equivFin T).trans (finCongr hT1)
    let last := eT.symm 0
    let r (j : Fin 3) : Ω := if h : j.val < 2 then (eS.symm ⟨j.val,h⟩).val else last.val
    refine ⟨1, equiv_of_representatives hX m h0 hm 1 (fun j => b (r j)) ?_ ?_⟩
    · intro j hj
      have hj' : j.val < 2 := hj.resolve_left (by decide)
      apply hf
      change short (if h : j.val < 2 then (eS.symm ⟨j.val, h⟩).val else last.val)
      rw [dite_eq_left hj']
      exact (eS.symm ⟨j.val, hj'⟩).property
    · intro x
      let o : Ω := Quotient.mk'' x
      obtain ⟨a,ha⟩ := hr x
      by_cases h : short o
      · let k := eS ⟨o,h⟩
        let j : Fin 3 := ⟨k.val,by have := k.isLt; omega⟩
        have he : r j = o := by
          change (if hj : k.val < 2 then (eS.symm ⟨k.val,hj⟩).val else last.val) = o
          rw [dite_eq_left k.isLt]
          exact congrArg Subtype.val (eS.symm_apply_apply ⟨o,h⟩)
        exact ⟨j,a,he.symm ▸ ha⟩
      · have hlast : last = (⟨o,h⟩ : T) := eT.injective (Subsingleton.elim _ _)
        let j : Fin 3 := ⟨2, by decide⟩
        have he : r j = o := by simp [r, j, hlast]
        exact ⟨j, a, he.symm ▸ ha⟩

end Erdos1160.Order2520
