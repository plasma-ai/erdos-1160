module

public import Erdos1160.Order1440StabilizerAction
public import Erdos1160.Classes

import all Erdos1160.OrderThreeHundredSixtyRegularCount
import Erdos1160.OrderOneHundredFortyFourSharp

/-!
# Counting groups using a degree-ten chart at order 1440
-/

@[expose] public section

open Equiv

namespace Erdos1160

private abbrev Ambient1440 := Perm (Fin 10)

/-- The point stabilizer fixes one point, is transitive on the other nine,
and generates the full action together with one permutation. -/
def HasOrder1440DegreeTenChart (G : FiniteGrp.{0}) : Prop :=
  ∃ f : G →* Perm (Fin 10), Function.Injective f ∧
    ∃ N : Subgroup (Perm (Fin 10)), Nat.card N = 144 ∧ Order360NormalizerAction N ∧
      ∃ s : Perm (Fin 10), f.range = Subgroup.closure ((N : Set (Perm (Fin 10))) ∪ {s})

private theorem card_ambient1440 : Nat.card Ambient1440 = 3628800 := by
  rw [Nat.card_perm, Nat.card_fin]
  decide

/-- Counting point-stabilizer classes and a coset bounds the degree-ten family. -/
theorem gWith_order1440_degree_ten_chart_le :
    gWith HasOrder1440DegreeTenChart 1440 ≤ 78422400 := by
  classical
  let I := (fun N : Subgroup Ambient1440 => cls (FiniteGrp.of N)) ''
      {N : Subgroup Ambient1440 | Nat.card N = 144 ∧ Order360NormalizerAction N}
  have hI_le : I ⊆ cls '' {G : FiniteGrp.{0} | Nat.card G = 144} := by
    rintro c ⟨N, ⟨hN, _⟩, rfl⟩
    exact ⟨FiniteGrp.of N, hN, rfl⟩
  have hIfin : I.Finite := (classes_finite 144).subset hI_le
  let : Fintype I := hIfin.fintype
  let J (i : I) : Subgroup Ambient1440 := i.property.choose
  have hJ (i : I) : (Nat.card (J i) = 144 ∧ Order360NormalizerAction (J i)) ∧
      cls (FiniteGrp.of (J i)) = i.val := i.property.choose_spec
  let A (i : I) := Ambient1440 ⧸ J i
  let rep {i : I} (q : A i) : Ambient1440 := Classical.choose (QuotientGroup.mk_surjective q)
  have hrep {i : I} (q : A i) : (rep q : A i) = q := Classical.choose_spec (QuotientGroup.mk_surjective q)
  let model (c : Σ i : I, A i) := cls (FiniteGrp.of
    (Subgroup.closure ((J c.1 : Set Ambient1440) ∪ {rep c.2})))
  have hcover : classesWith HasOrder1440DegreeTenChart 1440 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨_, f, hf, N, hN, hprof, s, hs⟩, rfl⟩
    let i : I := ⟨cls (FiniteGrp.of N), N, ⟨hN, hprof⟩, rfl⟩
    obtain ⟨w⟩ := (cls_eq_iff (FiniteGrp.of N) (FiniteGrp.of (J i))).mp (hJ i).2.symm
    obtain ⟨z, hz⟩ := order1440_normalizer_action_conjugate N (J i) hN hprof (hJ i).1.2 w
    let c := (MulAut.conj z).toMonoidHom
    let f' := c.comp f
    have hf' : Function.Injective f' := (MulAut.conj z).injective.comp hf
    have hrange : Subgroup.closure ((J i : Set Ambient1440) ∪ {c s}) = f'.range := by
      rw [show f'.range = f.range.map c by rw [MonoidHom.range_comp], hs,
        MonoidHom.map_closure, Set.image_union, Set.image_singleton]
      rw [← Subgroup.coe_map, show N.map c = J i from hz]
    let q : A i := c s
    have hmodels := closure_eq_of_same_coset (J i) (hrep q)
    exact ⟨⟨i, q⟩, ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hf').trans (MulEquiv.subgroupCongr (hrange.symm.trans hmodels.symm))⟩).symm⟩
  have hIcard : Nat.card I ≤ 3112 := by
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hI_le (classes_finite 144)).trans g_one_hundred_forty_four_le_3112
  have hA (i : I) : Nat.card (A i) = 25200 := by
    have hp := (J i).card_mul_index
    rw [(hJ i).1.1, card_ambient1440, Subgroup.index_eq_card] at hp
    change 144 * Nat.card (A i) = 3628800 at hp
    omega
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Σ i : I, A i) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : I, Nat.card (A i) := Nat.card_sigma
    _ = 25200 * Nat.card I := by
      simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Nat.card_eq_fintype_card, Nat.mul_comm]
      rfl
    _ ≤ 78422400 := Nat.mul_le_mul_left _ hIcard

end Erdos1160

/-- info: 'Erdos1160.gWith_order1440_degree_ten_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1440_degree_ten_chart_le
