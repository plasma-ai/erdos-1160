module

public import Erdos1160.PrimePairStabilizer

import all Erdos1160.MarkedMoverCount
import Erdos1160.PrimePairNormalizer
import Erdos1160.SylowCore

/-! # Counting the marked images by normalizer cosets -/

@[expose] public section

open CategoryTheory Equiv Subgroup MulAction

namespace Erdos1160.SeedFifteen.PrimePairRow

variable (r : PrimePairRow)

private theorem faithful_model (G : FiniteGrp.{0}) (hG : Nat.card G = r.order)
    (hn : IsSimpleGroup G) :
    ∃ y : normalizer (r.pairStabilizer : Set (Perm r.Points)),
      Nonempty (G ≃* ↥(r.markedStabilizer ⊔ zpowers (y : Perm r.Points))) := by
  obtain ⟨I, ⟨e⟩, hP, _, _, hS, htrans⟩ := r.exists_marked_image G hG hn
  obtain ⟨y, hy, ha, h0⟩ := r.exists_swap_mover hS hP htrans
  exact ⟨⟨y, r.swap_mem_pair_normalizer hS hy ha h0⟩,
    ⟨e.trans (MulEquiv.subgroupCongr (r.image_eq_sup_stabilizer hS hP hy ha))⟩⟩

private theorem actual_pair_bound (G : FiniteGrp.{0}) (hG : Nat.card G = r.order)
    (hn : IsSimpleGroup G) :
    Nat.card r.pairStabilizer = r.h ∧
      Nat.card (normalizer (r.pairStabilizer : Set (Perm r.Points))) ≤ r.normalizerBudget := by
  obtain ⟨I, _, hP, hSN, hScard, hS, _⟩ := r.exists_marked_image G hG hn
  have hSfix : r.markedStabilizer ≤ stabilizer (Perm r.Points) r.markedPoint :=
    hS.symm ▸ inf_le_right
  have hD := r.card_pairStabilizer hP hSfix hScard
  let : IsCyclic r.pairStabilizer := r.isCyclic_pairStabilizer hSN hD
  have hdN : r.pairStabilizer ≤ normalizer (zpowers r.primeCycle : Set (Perm r.Points)) :=
    (show r.pairStabilizer ≤ r.markedStabilizer by
      unfold pairStabilizer
      exact inf_le_left).trans hSN
  have hfix : ∀ d ∈ r.pairStabilizer, d (0 : r.Points) = 0 := by
    intro d hd
    have h : d ∈ r.markedStabilizer ⊓ stabilizer (Perm r.Points) (0 : r.Points) := hd
    exact h.2
  exact ⟨hD, r.pair_normalizer_bound r.pairStabilizer r.primeCycle
    r.orderOf_primeCycle (by cases r <;> decide : r.markedPoint ≠ 0) r.primeCycle_fixed hD hdN hfix⟩

/-- The quotient of the pair normalizer by the pair stabilizer bounds simple classes. -/
theorem simple_count :
    gWith (fun G => IsSimpleGroup G) r.order ≤ r.price := by
  classical
  let X := classesWith (fun G => IsSimpleGroup G) r.order
  by_cases hX : X.Nonempty
  · obtain ⟨_, G, ⟨hG, hn⟩, _⟩ := hX
    obtain ⟨hD, hN⟩ := r.actual_pair_bound G hG hn
    let S := r.markedStabilizer
    let D := r.pairStabilizer
    let N := normalizer (D : Set (Perm r.Points))
    let J := D.subgroupOf N
    let Q := N ⧸ J
    have hDS : D ≤ S := by
      change S ⊓ stabilizer (Perm r.Points) (0 : r.Points) ≤ S
      exact inf_le_left
    let rep (q : Q) : N := (QuotientGroup.mk_surjective q).choose
    have hrep (q : Q) : (rep q : Q) = q := (QuotientGroup.mk_surjective q).choose_spec
    let model (q : Q) := cls (FiniteGrp.of (↥(S ⊔ zpowers (rep q : Perm r.Points))))
    have hcover : X ⊆ Set.range model := by
      rintro _ ⟨E, ⟨hE, hnone⟩, rfl⟩
      obtain ⟨y, ⟨e⟩⟩ := r.faithful_model E hE hnone
      let q : Q := y
      have heq : ((rep q : Perm r.Points) : Perm r.Points ⧸ S) = (y : Perm r.Points) := by
        apply QuotientGroup.eq.mpr
        have hy := QuotientGroup.eq.mp (hrep q)
        exact hDS (show ((rep q : Perm r.Points)⁻¹ * (y : Perm r.Points)) ∈ D from hy)
      have hmodels : S ⊔ zpowers (rep q : Perm r.Points) =
          S ⊔ zpowers (y : Perm r.Points) := by
        simpa only [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] using
          closure_eq_of_same_coset S heq
      exact ⟨q, ((cls_eq_iff E _).mpr ⟨e.trans (MulEquiv.subgroupCongr hmodels.symm)⟩).symm⟩
    have hJ : Nat.card J = r.h :=
      (Nat.card_congr (subgroupOfEquivOfLe (show D ≤ N from Subgroup.le_normalizer)).toEquiv).trans hD
    have hp := J.card_mul_index
    rw [hJ, J.index_eq_card] at hp
    change r.h * Nat.card Q = Nat.card N at hp
    change Nat.card N ≤ r.normalizerBudget at hN
    change X.ncard ≤ r.price
    calc
      _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
      _ ≤ Nat.card Q := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ ≤ r.price := (Nat.le_div_iff_mul_le r.h_pos).mpr (by rw [Nat.mul_comm, hp]; exact hN)
  · have he : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hX
    change X.ncard ≤ r.price
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

end Erdos1160.SeedFifteen.PrimePairRow

namespace Erdos1160.SeedFifteen

theorem gWith_order18960_simple_le :
    gWith (fun G => IsSimpleGroup G) 18960 ≤ 1366817045192789516578458236878848000000 :=
  PrimePairRow.order18960.simple_count

theorem gWith_order25560_simple_le :
    gWith (fun G => IsSimpleGroup G) 25560 ≤ 851350500000000000000 :=
  PrimePairRow.order25560.simple_count

theorem gWith_order32040_simple_le :
    gWith (fun G => IsSimpleGroup G) 32040 ≤ 19773629917122657266558702714880000 :=
  PrimePairRow.order32040.simple_count

end Erdos1160.SeedFifteen

#print axioms Erdos1160.SeedFifteen.gWith_order18960_simple_le
#print axioms Erdos1160.SeedFifteen.gWith_order25560_simple_le
#print axioms Erdos1160.SeedFifteen.gWith_order32040_simple_le
