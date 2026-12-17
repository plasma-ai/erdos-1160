module

public import Erdos1160.PrimeSylowInvolutionModel
public import Erdos1160.Classes
import Mathlib.GroupTheory.Perm.Fin

/-!
# Simple groups of orders 4960 and 6072

After a Sylow generator is fixed as a prime cycle, each group is specified
by a fixed-point-free involution. These are the perfect matchings of the
32 or 24 points of the Sylow action.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem simple_count_le_fixed_free_involution_type {n d k : ℕ} (hdeg : d = 2 * k)
    (c : Perm (Fin d))
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → IsSimpleGroup G →
      ∃ t : Perm (Fin d), t ^ 2 = 1 ∧ (∀ x, t x ≠ x) ∧ Nonempty (G ≃* ↥(zpowers c ⊔ zpowers t))) :
    gWith (fun G => IsSimpleGroup G) n ≤ Nat.card {t : Perm (Fin d) //
      t.cycleType = Multiset.replicate k 2} := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := {t : Perm (Fin d) // t.cycleType = Multiset.replicate k 2}
  let f (t : T) := cls (FiniteGrp.of ↥(zpowers c ⊔ zpowers t.val))
  have hc : classesWith (fun G => IsSimpleGroup G) n ⊆ Set.range f := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    obtain ⟨t, ht, hf, he⟩ := hcover G hG hs
    have ht' := Perm.cycleType_of_pow_prime_eq_one ht
    have hsup : t.support = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => Perm.mem_support.mpr (hf x)
    have hsize := t.sum_cycleType
    rw [hsup, Finset.card_univ, Fintype.card_fin, ht', Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsize
    have hk : t.cycleType.card = k := by omega
    refine ⟨⟨t, ht'.trans (by rw [hk])⟩, ((cls_eq_iff G _).mpr he).symm⟩
  exact (Set.ncard_le_ncard hc (Set.finite_range f)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

/-- A marked 31-cycle and one of the perfect matchings of 32 points suffice. -/
theorem gWith_order4960_simple_le :
    gWith (fun G => IsSimpleGroup G) 4960 ≤ 191898783962510625 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let c := Fin.cycleRange (30 : Fin 32)
  have hc : c.cycleType = {31} := Fin.cycleType_cycleRange (by decide : (30 : Fin 32) ≠ 0)
  have h := simple_count_le_fixed_free_involution_type (k := 16) (n := 4960) (by decide) c (by
    intro G hG hs
    exact simple_prime_sylow_fixed_free_mover_cover (p := 31) (k := 160) (m := 155) (i := 5)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) c hc G hG)
  refine h.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType, Fintype.card_fin]
  decide +kernel

/-- A marked 23-cycle and one of the perfect matchings of 24 points suffice. -/
theorem gWith_order6072_simple_le :
    gWith (fun G => IsSimpleGroup G) 6072 ≤ 316234143225 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let c := Fin.cycleRange (22 : Fin 24)
  have hc : c.cycleType = {23} := Fin.cycleType_cycleRange (by decide : (22 : Fin 24) ≠ 0)
  have h := simple_count_le_fixed_free_involution_type (k := 12) (n := 6072) (by decide) c (by
    intro G hG hs
    exact simple_prime_sylow_fixed_free_mover_cover (p := 23) (k := 264) (m := 253) (i := 11)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) c hc G hG)
  refine h.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType, Fintype.card_fin]
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order4960_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order4960_simple_le

/-- info: 'Erdos1160.gWith_order6072_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order6072_simple_le
