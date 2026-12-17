module

public import Erdos1160.Order25920ModelCover
import Erdos1160.OrderEightyOneCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # An upper bound on the number of simple groups of order 25920 -/

@[expose] public section

open Finset

namespace Erdos1160.Order25920

private def actorBudget : ℕ := genericActionBudget 16 * fiveBudget 16 ^ 2 +
  (markedPrice (nonElementaryActionBudget 39) + ∑ i : Fin 7, ordinaryPrice (ordinaryPointCount i))

private theorem actor_model_price (R : FiniteGrp.{0}) (hR : Nat.card R = 81) :
    gWith (ActorModel R) 25920 ≤ actorBudget := by
  let F : Option (Option (Fin 7)) → FiniteGrp.{0} → Prop
    | none => SmallModel R
    | some none => fun G => (¬ Nonempty (R ≃* ElementaryActor)) ∧ MarkedModel R 39 G
    | some (some i) => OrdinaryModel R (ordinaryPointCount i)
  have cover := Higman.gWith_le_sum_of_order_cover (P := ActorModel R) F (n := 25920) (by
    intro G _ h
    rcases h with h | ⟨i,h⟩ | h
    · exact ⟨none,h⟩
    · exact ⟨some (some i),h⟩
    · exact ⟨some none,h⟩)
  have hm : gWith (F (some none)) 25920 ≤ markedPrice (nonElementaryActionBudget 39) := by
    by_cases hn : Nonempty (R ≃* ElementaryActor)
    · have empty : classesWith (F (some none)) 25920 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨G,⟨_,no,_⟩,rfl⟩
        exact no hn
      change (classesWith (F (some none)) 25920).ncard ≤ _
      rw [empty,Set.ncard_empty]
      exact Nat.zero_le _
    · exact (Higman.gWith_le_of_order_cover (P := F (some none)) (fun _ _ h => h.2)).trans
        (marked_non_elementary_price R hR hn)
  have ho (i : Fin 7) : gWith (F (some (some i))) 25920 ≤ ordinaryPrice (ordinaryPointCount i) := by
    have cert : ∀ j : Fin 7, ordinaryPointCount j + 1 ∈ ordinaryDegrees ∧
        ordinaryPointCount j + 1 ≤ 40 := by decide +kernel
    exact ordinary_model_price R hR (cert i).1 (cert i).2
  simp only [Fintype.sum_option] at cover
  exact cover.trans (Nat.add_le_add (small_model_price R hR)
    (Nat.add_le_add hm (Finset.sum_le_sum fun i _ => ho i)))

set_option maxRecDepth 8192 in
theorem gWith_order25920_simple_le :
    gWith (fun G => IsSimpleGroup G) 25920 ≤ 3494787186447818324615765404432162552466595 := by
  classical
  let C := cls '' {G : FiniteGrp.{0} | Nat.card G = 81}
  let : Finite C := (classes_finite 81).to_subtype
  let : Fintype C := Fintype.ofFinite _
  have rep (c : C) : ∃ R : FiniteGrp.{0}, Nat.card R = 81 ∧ cls R = c.val := c.property
  let R (c : C) := (rep c).choose
  let F : Option C → FiniteGrp.{0} → Prop
    | none => MarkedModel ElementaryActor 6
    | some c => ActorModel (R c)
  have cover := Higman.gWith_le_sum_of_order_cover (P := fun G => IsSimpleGroup G) F (n := 25920) (by
    intro G hG hs
    let : IsSimpleGroup G := hs
    rcases order25920_models hG with he | ⟨P,hp,hit⟩
    · exact ⟨none,he⟩
    · let c : C := ⟨cls (FiniteGrp.of P),FiniteGrp.of P,hp,rfl⟩
      have eq : cls (R c) = cls (FiniteGrp.of P) := (rep c).choose_spec.2
      obtain ⟨u⟩ := (cls_eq_iff (R c) (FiniteGrp.of P)).mp eq
      exact ⟨some c,hit (R c) u⟩)
  have hE : Nat.card ElementaryActor = 81 := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_fun,Nat.card_fin,Nat.card_zmod]
    decide
  have hC : Nat.card C ≤ 15 := (Nat.card_coe_set_eq _).le.trans g_eighty_one_le_15
  rw [Fintype.sum_option] at cover
  have hsum : (∑ c : C, gWith (F (some c)) 25920) ≤ Nat.card C * actorBudget := by
    calc
      _ ≤ ∑ _c : C, actorBudget := Finset.sum_le_sum fun c _ => actor_model_price (R c) (rep c).choose_spec.1
      _ = _ := by simp [Nat.card_eq_fintype_card]
  exact cover.trans ((Nat.add_le_add (marked_six_orbit_price ElementaryActor hE)
    (hsum.trans (Nat.mul_le_mul_right _ hC))).trans (by decide +kernel))

theorem gWith_order25920_simple_le_two_pow_142 :
    gWith (fun G => IsSimpleGroup G) 25920 ≤ 2 ^ 142 :=
  gWith_order25920_simple_le.trans (by decide +kernel)

end Erdos1160.Order25920

#print axioms Erdos1160.Order25920.gWith_order25920_simple_le
