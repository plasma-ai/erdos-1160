module

public import Erdos1160.SchurConjugateSum
public import Mathlib.GroupTheory.Sylow

/-!
# Double cosets of a subgroup of prime order

Outside the normalizer, every double coset has cardinality the square of
the prime. The sum of a bi-invariant function with algebraic integer values
over this part of the group is divisible by that square.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.CharacterRows

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

private theorem generator [Finite G] {P : Subgroup G} (hP : Nat.card P = p)
    {x : G} (hx : x ∈ P) (hne : x ≠ 1) : zpowers x = P := by
  have hd := P.orderOf_dvd_natCard hx
  rw [hP] at hd
  have he := ((Nat.dvd_prime (Fact.out : p.Prime)).mp hd).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))
  exact eq_of_le_of_card_ge (zpowers_le.mpr hx) (by rw [Nat.card_zpowers, hP, he])

private theorem injective_double_coset [Finite G] (P : Subgroup G) (hP : Nat.card P = p)
    (g : G) (hg : g ∉ normalizer (P : Set G)) :
    Function.Injective (fun z : P × P => z.1.val * g * z.2.val) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  change a.val * g * b.val = c.val * g * d.val at h
  have he : MulAut.conj g (d.val * b.val⁻¹) = c.val⁻¹ * a.val := by
    rw [MulAut.conj_apply]
    calc
      _ = c.val⁻¹ * (c.val * g * d.val) * b.val⁻¹ * g⁻¹ := by group
      _ = _ := by rw [← h]; group
  have hb : d.val * b.val⁻¹ = 1 := by
    by_contra hne
    have ha : c.val⁻¹ * a.val ≠ 1 := by
      rw [← he, map_ne_one_iff _ (MulAut.conj g).injective]
      exact hne
    have hb := generator hP (P.mul_mem d.property (P.inv_mem b.property)) hne
    have hc := generator hP (P.mul_mem (P.inv_mem c.property) a.property) ha
    apply hg
    apply mem_normalizer_iff_map_conj_eq.mpr
    conv_lhs => rw [← hb, MonoidHom.map_zpowers]
    exact (congrArg zpowers he).trans hc
  have hbd : d = b := Subtype.ext (mul_inv_eq_one.mp hb)
  subst d
  exact Prod.ext (Subtype.ext (mul_right_cancel (mul_right_cancel h))) rfl

variable [Fintype G]

private theorem sum_outside_normalizer (P : Subgroup G) (hP : Nat.card P = p)
    (f : G → ℂ) (hf : ∀ g, IsIntegral ℤ (f g))
    (hinv : ∀ (g : G) (a b : P), f (a.val * g * b.val) = f g)
    (S : Finset G) (hout : ∀ g ∈ S, g ∉ normalizer (P : Set G))
    (hS : ∀ g ∈ S, ∀ a b : P, a.val * g * b.val ∈ S) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ ∑ g ∈ S, f g = (p : ℂ) ^ 2 * z := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · exact ⟨0, isIntegral_zero, by simp [he]⟩
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr he
    let F (z : P × P) : G := z.1.val * x * z.2.val
    let D := univ.image F
    have hD : D ⊆ S := by
      intro y hy
      obtain ⟨z, _, rfl⟩ := mem_image.mp hy
      exact hS x hx z.1 z.2
    have hstab (g : G) (hg : g ∈ D) (a b : P) : a.val * g * b.val ∈ D := by
      obtain ⟨⟨c, d⟩, _, rfl⟩ := mem_image.mp hg
      exact mem_image.mpr ⟨(a * c, d * b), mem_univ _, by simp [F, mul_assoc]⟩
    have hlt : S \ D ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (mem_image.mpr ⟨(1, 1), mem_univ _, by simp [F]⟩)
    have hT (g : G) (hg : g ∈ S \ D) (a b : P) : a.val * g * b.val ∈ S \ D := by
      obtain ⟨hg, hn⟩ := mem_sdiff.mp hg
      refine mem_sdiff.mpr ⟨hS g hg a b, fun h => hn ?_⟩
      simpa [mul_assoc] using hstab _ h a⁻¹ b⁻¹
    obtain ⟨z, hz, heq⟩ := ih _ hlt (fun g h => hout _ (mem_sdiff.mp h).1) hT
    have hsum : ∑ g ∈ D, f g = (p : ℂ) ^ 2 * f x := by
      unfold D
      rw [sum_image (injective_double_coset P hP x (hout x hx)).injOn]
      simp only [hinv, sum_const, card_univ, Fintype.card_eq_nat_card, Nat.card_prod, hP,
        sq, nsmul_eq_mul, Nat.cast_mul]
    refine ⟨z + f x, hz.add (hf x), ?_⟩
    rw [← sum_sdiff hD, heq, hsum, mul_add]

/-- Only the normalizer contributes modulo the square of the prime. -/
theorem normalizer_congruence (P : Subgroup G) (hP : Nat.card P = p)
    (f : G → ℂ) (hf : ∀ g, IsIntegral ℤ (f g))
    (hinv : ∀ (g : G) (a b : P), f (a.val * g * b.val) = f g)
    (c : ℂ) (hc : ∀ g ∈ normalizer (P : Set G), f g = c) :
    ∃ z : ℂ, IsIntegral ℤ z ∧ ∑ g, f g =
      Nat.card (normalizer (P : Set G)) * c + (p : ℂ) ^ 2 * z := by
  classical
  let N := normalizer (P : Set G)
  let S := univ.filter (· ∉ N)
  have hS (g : G) (hg : g ∈ S) (a b : P) : a.val * g * b.val ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hg).2 ?_⟩
    simpa [mul_assoc] using N.mul_mem (N.inv_mem (P.le_normalizer a.property))
      (N.mul_mem h (N.inv_mem (P.le_normalizer b.property)))
  obtain ⟨z, hz, he⟩ := sum_outside_normalizer P hP f hf hinv S
    (fun g hg => (mem_filter.mp hg).2) hS
  refine ⟨z, hz, ?_⟩
  rw [← sum_filter_add_sum_filter_not univ (· ∈ N), he]
  congr 1
  rw [sum_congr rfl (fun g hg => hc g (mem_filter.mp hg).2), sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, Fintype.card_eq_nat_card]

end Erdos1160.CharacterRows
