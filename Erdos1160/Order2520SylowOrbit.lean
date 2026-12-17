module

public import Erdos1160.Order2520SylowFusion
import Erdos1160.PrimeInvertingOrbitFixedPoints

/-!
# Inversion on a 35-element orbit in degree 36
-/

@[expose] public section

open Subgroup MulAction
open scoped IsMulCommutative

namespace Erdos1160

/-- A cyclic group of order 35 with a point moved by both prime-order powers has
a 35-element orbit. In degree 36 its orbit quotient has at most two points. -/
theorem orbitQuotient_zpowers_le_two_of_order_thirty_five {G X : Type*} [Group G]
    [Finite G] [Finite X] [MulAction G X] {z : G} (hz : orderOf z = 35) (hX : Nat.card X = 36)
    (Y : X) (h5 : z ^ 5 • Y ≠ Y) (h7 : z ^ 7 • Y ≠ Y) :
    Nat.card (orbitRel.Quotient (zpowers z) X) ≤ 2 := by
  classical
  let T := zpowers z
  let S := stabilizer T Y
  let a : T := ⟨z, mem_zpowers z⟩
  let : IsCyclic T := isCyclic_zpowers z
  let : IsMulCommutative T := (inferInstance : IsCyclic T).isMulCommutative
  have hT : Nat.card T = 35 := (Nat.card_zpowers z).trans hz
  have hd : S.index ∣ 35 := hT ▸ S.index_dvd_card
  have ha := S.pow_index_mem a
  have harith : ∀ d ∈ (35 : ℕ).divisors, d = 1 ∨ d = 5 ∨ d = 7 ∨ d = 35 := by decide
  have hidx : S.index = 35 := by
    rcases harith _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
    · rw [h, pow_one] at ha
      exact (h5 (S.pow_mem ha 5)).elim
    · rw [h] at ha
      exact (h5 ha).elim
    · rw [h] at ha
      exact (h7 ha).elim
    · exact h
  let A := orbit T Y
  have hA : A.ncard = 35 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (orbitEquivQuotientStabilizer T Y)]
    exact S.index_eq_card.symm.trans hidx
  have hc : (Set.univ \ A).ncard = 1 := by
    have he := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ A)
    rw [Set.ncard_univ, hX, hA] at he
    omega
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hc
  let Ω := orbitRel.Quotient T X
  let f : Bool → Ω := fun s => if s then Quotient.mk'' Y else Quotient.mk'' b
  have hf : Function.Surjective f := by
    intro o
    by_cases h : o.out ∈ A
    · exact ⟨true, (Quotient.sound' (orbitRel_apply.mpr h)).symm.trans (Quotient.out_eq' o)⟩
    · have hm : o.out ∈ (Set.univ \ A) := ⟨Set.mem_univ _, h⟩
      have he : o.out = b := Set.mem_singleton_iff.mp (hb ▸ hm)
      exact ⟨false, (congrArg Quotient.mk'' he).symm.trans (Quotient.out_eq' o)⟩
  exact (Nat.card_le_card_of_surjective f hf).trans_eq (by rw [Nat.card_eq_fintype_card]; decide)

end Erdos1160
