module

public import Erdos1160.SylowCore
public import Erdos1160.SylowFourInvolutionFusion
public import Mathlib.GroupTheory.Transfer
import all Erdos1160.Order1980Simple
import all Erdos1160.SylowFourInvolutionFusion
import Mathlib.Tactic.Group

/-!
# Transfer in a centralizer with Sylow two-subgroups of order four

All nonidentity elements of the Sylow subgroup are conjugate in the
simple group. In the centralizer of one of them, the normalizer must
centralize the Sylow subgroup. Transfer then gives a retraction.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Finite G] [Fact (Nat.Prime 2)]

theorem sylow_fusion [IsSimpleGroup G] (P : Sylow 2 G) (hP : Nat.card P = 4)
    (hi : 1 < P.index) :
    (∀ x : P, x ≠ 1 → orderOf x = 2) ∧
    (∀ x y : G, orderOf x = 2 → orderOf y = 2 → IsConj x y) := by
  have hn := noncentral_sylow_normalizer_of_simple P (by omega) hi
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 (by rw [hP]; decide)
  have ht' : t ≠ 1 := by intro h; simp [h] at ht
  refine ⟨fun x hx => ?_, fun _ _ => isConj_of_orderOf_eq_two_of_noncentral_sylow_four P hP hn⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_mem_nonidentity_sylow_four P hP hn ht' hx)
  change MulAut.conj g t.val = x.val at hg
  rw [← Subgroup.orderOf_coe, ← hg, (MulAut.conj g).orderOf_eq, Subgroup.orderOf_coe, ht]

theorem retraction (P : Sylow 2 G) (hP : Nat.card P = 4)
    (ho : ∀ x : P, x ≠ 1 → orderOf x = 2)
    (t : P) (ht : t ≠ 1) (hc : (t : G) ∈ center G) :
    ∃ φ : G →* P, (∀ a : P, φ a.val = a) ∧ Nat.card φ.ker = P.index := by
  classical
  have hn : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
    by_contra h
    have hall (x : P) : x ∈ ({1, t} : Set P) := by
      by_cases hx : x = 1
      · exact .inl hx
      obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_mem_nonidentity_sylow_four P hP h ht hx)
      right
      apply Subtype.ext
      rw [← hg, mem_center_iff.mp hc g, mul_inv_cancel_right]
    have hle := Set.ncard_le_ncard (show Set.univ ⊆ ({1, t} : Set P) from fun x _ => hall x)
    rw [Set.ncard_univ, Set.ncard_pair ht.symm, hP] at hle
    omega
  refine ⟨MonoidHom.transferSylow P hn, ?_,
    (MonoidHom.ker_transferSylow_isComplement' P hn).index_eq_card.symm⟩
  intro a
  rw [MonoidHom.transferSylow_eq_pow P hn a.val a.property]
  apply Subtype.ext
  change a.val ^ P.index = a.val
  by_cases ha : a = 1
  · simp [ha]
  rw [← pow_mod_orderOf, Subgroup.orderOf_coe, ho a ha,
    Nat.mod_two_ne_zero.mp (mt Nat.dvd_of_mod_eq_zero P.not_dvd_index), pow_one]

end Erdos1160.Klein
