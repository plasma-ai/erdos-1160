module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.HigmanClassTwoCount

import all Erdos1160.FrattiniCoordinates

/-!
# High-rank binary kernels of order 256

Maximal rank gives an elementary abelian group. One rank below maximal,
the Frattini subgroup has order two and gives a central square coordinate.
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- At one generator below maximal rank, a binary group has one central
square coordinate and spanning Higman coordinates. -/
theorem rank_pred_max_binary_higman {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hcard : Nat.card G = 2 ^ (n + 1)) (hrank : Group.rank G = n) :
    ∃ b : Higman.Idx n → Fin 1 → ZMod 2, Higman.Spans b ∧ Nonempty (Higman.HG b ≃* G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card hcard
  let F := frattini G
  have hF : Nat.card F = 2 := by
    have h := F.card_mul_index
    rw [F.index_eq_card, card_frattini_quotient_two_pow_rank hP, hrank, hcard,
      pow_succ'] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos n) h
  obtain ⟨Z, hZ, hzcenter, hzF⟩ := exists_central_prime_le_normal hP F (by rw [hF])
  have heq : Z = F := Subgroup.eq_of_le_of_card_ge hzF (hF.trans hZ.symm).le
  have hFcenter : F ≤ center G := heq ▸ hzcenter
  let S := closure (Set.range fun x : G => x ^ 2)
  have hSF : S ≤ F := by
    change closure (Set.range fun x : G => x ^ 2) ≤ F
    rw [closure_le]
    rintro _ ⟨x, rfl⟩
    exact sq_mem_frattini_of_isPGroup_two hP x
  have hS : Nat.card S = 2 := by
    have hle := (Subgroup.card_le_of_le hSF).trans_eq hF
    have hpos : 0 < Nat.card S := Nat.card_pos
    by_contra hne
    have hbot : S = ⊥ := S.eq_bot_of_card_eq (by omega)
    have hsq (x : G) : x ^ 2 = 1 := by
      have hx : x ^ 2 ∈ S := subset_closure ⟨x, rfl⟩
      rwa [hbot, mem_bot] at hx
    obtain ⟨d, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq
    have hd : d = n := (rank_binary_coordinates d).symm.trans ((Group.rank_congr e).symm.trans hrank)
    have hc : Nat.card (Multiplicative (Fin d → ZMod 2)) = 2 ^ (n + 1) :=
      (Nat.card_congr e.toEquiv).symm.trans hcard
    change Nat.card (Fin d → ZMod 2) = _ at hc
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, hd] at hc
    exact (Nat.lt_succ_self n).ne (Nat.pow_right_injective (by decide : 1 < 2) hc)
  have hsquare (x : S) : x ^ 2 = 1 := by
    rw [← hS]
    exact pow_card_eq_one'
  obtain ⟨d, k, b, hb, ⟨e⟩⟩ :=
    Higman.exists_spanning_higman_of_central_squares (hSF.trans hFcenter) hsquare
  have hsc : Nat.card (closure (Set.range fun x : Higman.HG b => x ^ 2)) = Nat.card S := by
    change _ = Nat.card (closure (Set.range fun x : G => x ^ 2))
    rw [← Higman.map_square_closure_eq e]
    exact Nat.card_congr
      ((closure (Set.range fun x : Higman.HG b => x ^ 2)).equivMapOfInjective
        e.toMonoidHom e.injective).toEquiv
  have hk' : 2 ^ k = 2 := (Higman.card_square_closure_HG hb).symm.trans (hsc.trans hS)
  have hk : k = 1 := Nat.pow_right_injective (by decide : 1 < 2) hk'
  have hdk : d + k = n + 1 := Nat.pow_right_injective (by decide : 1 < 2)
    ((Higman.card_HG b).symm.trans ((Nat.card_congr e.toEquiv).trans hcard))
  have hd : d = n := by omega
  subst d
  subst k
  exact ⟨b, hb, ⟨e⟩⟩

/-- A binary group of maximal generator rank is elementary abelian. -/
theorem rank_max_binary {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hrank : Group.rank G = n) :
    Nonempty (G ≃* Multiplicative (Fin n → ZMod 2)) := by
  have hP : IsPGroup 2 G := IsPGroup.of_card hcard
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  have hsize : Nat.card G = Nat.card (G ⧸ frattini G) := by
    rw [card_frattini_quotient_two_pow_rank hP, hrank, hcard]
  let q := QuotientGroup.mk' (frattini G)
  have hbij : Function.Bijective q :=
    (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
  rw [hrank] at e
  exact ⟨(MulEquiv.ofBijective q hbij).trans e⟩

/-- A rank-seven group of order 256 has spanning Higman coordinates with
seven quotient coordinates and one central coordinate. -/
theorem order_two_fifty_six_rank_seven_higman {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 256) (hrank : Group.rank G = 7) :
    ∃ b : Higman.Idx 7 → Fin 1 → ZMod 2, Higman.Spans b ∧ Nonempty (Higman.HG b ≃* G) :=
  rank_pred_max_binary_higman (show Nat.card G = 2 ^ (7 + 1) from hcard) hrank

/-- At most one class of order 256 has generator rank eight. -/
theorem g_two_fifty_six_rank_eight_le_one :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 8) 256 ≤ 1 := by
  let C := cls (FiniteGrp.of (Multiplicative (Fin 8 → ZMod 2)))
  have hsub : classesWith (fun G : FiniteGrp.{0} => Group.rank G = 8) 256 ⊆ {C} := by
    rintro _ ⟨G, ⟨hcard, hrank⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr
      ((cls_eq_iff _ _).2 (rank_max_binary (show Nat.card G = 2 ^ 8 from hcard) hrank))
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

end Erdos1160

/-- info: 'Erdos1160.order_two_fifty_six_rank_seven_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_two_fifty_six_rank_seven_higman

/-- info: 'Erdos1160.g_two_fifty_six_rank_eight_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_fifty_six_rank_eight_le_one
