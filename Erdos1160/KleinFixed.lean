module

public import Erdos1160.KleinRank
import Mathlib.Tactic.Group

/-!
# The odd part of the centralizer of the Klein group

The normalizer of the Sylow subgroup acts on this odd subgroup F.
Conjugation therefore gives the same character sum on each of the
three nonidentity cosets of F in the centralizer.
-/

@[expose] public section

open Subgroup Finset
open scoped IsMulCommutative

namespace Erdos1160.Klein

variable {G : Type} [Group G] {P : Sylow 2 G} {t : G} {K : Subgroup G} {h : ℕ}

theorem Section.normalizes_fixed (S : Section P t K h) (g : G) (hg : g ∈ normalizer (P : Set G)) :
    g ∈ normalizer (↑(K ⊓ centralizer (P : Set G)) : Set G) := by
  let F := K ⊓ centralizer (P : Set G)
  have he (x : G) : x ∈ F ↔ x ∈ centralizer (P : Set G) ∧ ¬ 2 ∣ orderOf x := by
    refine ⟨fun hx => ⟨hx.2, ((S.complement x).mp hx.1).2⟩, fun hx => ⟨?_, hx.1⟩⟩
    exact (S.complement x).mpr ⟨mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp hx.1 t S.mem).symm, hx.2⟩
  have hm (u : G) (hu : u ∈ normalizer (P : Set G)) (x : G) (hx : x ∈ F) :
      MulAut.conj u x ∈ F := by
    rw [he, (MulAut.conj u).orderOf_eq]
    rw [he] at hx
    refine ⟨fun y hy => ?_, hx.2⟩
    obtain ⟨z, rfl⟩ := (MulAut.conj u).surjective y
    have hz : z ∈ P := (mem_normalizer_iff.mp hu z).mpr hy
    rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hx.1 z hz]
  refine mem_normalizer_iff.mpr fun x => ⟨hm g hg x, fun hx => ?_⟩
  have hu := hm g⁻¹ (inv_mem hg) _ hx
  change x ∈ F
  simpa [MulAut.conj_apply, mul_assoc] using hu

variable [Fintype G]

local instance kleinFixedPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem Section.fixed_sum (S : Section P t K h) (F : Subgroup G) [Fintype F]
    (hF : F = K ⊓ centralizer (P : Set G)) (χ : Irr G) (a : P) (ha : a ≠ 1) :
    ∑ z : F, χ (a.val * z.val) = ∑ z : F, χ (t * z.val) := by
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) S.card
  obtain ⟨g, hg⟩ := isConj_iff.mp (S.fusion t a.val S.order
    ((Subgroup.orderOf_coe a).trans (S.involutions a ha)))
  have hg' : (g⁻¹)⁻¹ * t * g⁻¹ = a.val := by rw [inv_inv]; exact hg
  obtain ⟨u, hu, he⟩ := P.conj_eq_normalizer_conj_of_mem t g⁻¹ S.mem (by rw [hg']; exact a.property)
  have hu' : u⁻¹ ∈ normalizer (F : Set G) := by
    rw [hF]
    exact S.normalizes_fixed _ (inv_mem hu)
  let e : F ≃ F := Equiv.subtypeEquiv (MulAut.conj u⁻¹).toEquiv (mem_normalizer_iff.mp hu')
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro z _
  have ha' : a.val = MulAut.conj u⁻¹ t := by
    rw [MulAut.conj_apply, inv_inv, ← he, hg']
  rw [ha', show (e z).val = MulAut.conj u⁻¹ z.val from rfl, ← map_mul]
  exact χ.toClassFunction.apply_eq_of_isConj (isConj_iff.mpr ⟨u⁻¹, rfl⟩).symm

end Erdos1160.Klein
