module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Erdos1160.FixedSocleOuterCount
import Mathlib.GroupTheory.Index

/-!
# Counting automorphisms from two marked element images
-/

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160

/-- A permutation of prime order moves a positive multiple of that many
points, all in cycles of the same length. -/
def primeOrderPermutationCount (d p : ℕ) : ℕ :=
  ∑ j ∈ range (d / p), d.factorial /
    ((d - (j + 1) * p).factorial * p ^ (j + 1) * (j + 1).factorial)

theorem card_prime_order_permutations_le (d : ℕ) {p : ℕ} (hp : p.Prime) :
    Nat.card {g : Perm (Fin d) // orderOf g = p} ≤ primeOrderPermutationCount d p := by
  classical
  let T (j : ℕ) : Finset (Perm (Fin d)) := {g | g.cycleType = Multiset.replicate (j + 1) p}
  let S : Finset (Perm (Fin d)) := {g | orderOf g = p}
  have hc : S ⊆ (range (d / p)).biUnion T := by
    intro g hg
    have hgp : orderOf g = p := by simpa [S] using hg
    obtain ⟨j, h⟩ := Perm.cycleType_prime_order (hgp.symm ▸ hp)
    rw [hgp] at h
    have hs := g.sum_cycleType
    rw [h, Multiset.sum_replicate, smul_eq_mul] at hs
    have hle : (j + 1) * p ≤ d := hs.le.trans (by simpa using g.support.card_le_univ)
    exact mem_biUnion.mpr ⟨j, mem_range.mpr ((Nat.le_div_iff_mul_le hp.pos).mpr hle),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Finset.card_le_card hc).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hsum : (j + 1) * p ≤ d := (Nat.le_div_iff_mul_le hp.pos).mp hj'
  have hcondition : (Multiset.replicate (j + 1) p).sum ≤ Fintype.card (Fin d) ∧
      ∀ n ∈ Multiset.replicate (j + 1) p, 2 ≤ n := by
    refine ⟨by simpa only [Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin] using hsum, ?_⟩
    exact fun n hn => (Multiset.eq_of_mem_replicate hn).symm ▸ hp.two_le
  change ({g : Perm (Fin d) | g.cycleType = Multiset.replicate (j + 1) p} : Finset _).card ≤ _
  rw [Perm.card_of_cycleType, ite_eq_left hcondition]
  simp only [Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul, Multiset.prod_replicate,
    Multiset.toFinset_replicate, Nat.succ_ne_zero, ite_false, Finset.prod_singleton,
    Multiset.count_replicate_self, le_refl]

/-- Restricting the group to any permutation subgroup can only reduce
the number of possible prime-order images. -/
theorem card_prime_order_subgroup_le {d p : ℕ} (H : Subgroup (Perm (Fin d))) (hp : p.Prime) :
    Nat.card {g : H // orderOf g = p} ≤ primeOrderPermutationCount d p := by
  let e (u : {g : H // orderOf g = p}) : {g : Perm (Fin d) // orderOf g = p} :=
    ⟨u.val.val, (orderOf_injective H.subtype H.subtype_injective u.val).trans u.property⟩
  have hi : Function.Injective e := fun x y h => Subtype.ext (Subtype.ext (congrArg
    (fun z : {g : Perm (Fin d) // orderOf g = p} => z.val) h))
  exact (Nat.card_le_card_of_injective e hi).trans (card_prime_order_permutations_le d hp)

/-- Automorphisms act freely on a generating pair. The two specified
image sets therefore bound the outer order after dividing by inner order. -/
theorem card_outer_mul_card_le_marked_images {G : Type*} [Group G] [Finite G]
    (hcent : center G = ⊥) (a y : G) (hgen : closure ({a, y} : Set G) = ⊤)
    (P Q : Set G) (hP : ∀ f : MulAut G, f a ∈ P) (hQ : ∀ f : MulAut G, f y ∈ Q) :
    Nat.card (OuterAutomorphismGroup G) * Nat.card G ≤ Nat.card P * Nat.card Q := by
  classical
  let : Finite (MulAut G) :=
    Finite.of_injective (fun a : MulAut G => (a : G → G)) DFunLike.coe_injective
  have hi : Function.Injective (MulAut.conj (G := G)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro g hg
    rw [← hcent]
    apply mem_center_iff.mpr
    intro x
    have hx := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) x
    change g * x * g⁻¹ = x at hx
    exact (mul_inv_eq_iff_eq_mul.mp hx).symm
  let I := (MulAut.conj (G := G)).range
  have hI : Nat.card I = Nat.card G := (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm
  have hcard := I.card_eq_card_quotient_mul_card_subgroup
  rw [hI] at hcard
  let eval (f : MulAut G) : P × Q := (⟨f a, hP f⟩, ⟨f y, hQ f⟩)
  have he : Function.Injective eval := by
    intro f g h
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact congrArg (fun z : P × Q => z.1.val) h
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact congrArg (fun z : P × Q => z.2.val) h
  calc
    _ = Nat.card (MulAut G) := hcard.symm
    _ ≤ Nat.card (P × Q) := Nat.card_le_card_of_injective eval he
    _ = _ := Nat.card_prod _ _

end Erdos1160
