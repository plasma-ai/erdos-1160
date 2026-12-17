module

public import Erdos1160.PairedPrimeEdgeMoment
public import Erdos1160.InvolutionCharacterCongruence

@[expose] public section

open Finset
open scoped Classical

namespace Erdos1160.PairedPrime

/-- Constant involution class-square coefficients give one integer equation for every signed edge. -/
theorem exists_degreeGraph_classSquare {p k n v : ℕ} [Fact p.Prime] (hp : 2 < p) (hpk : p = 2*k+1)
    {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G] (hG : Nat.card G = n)
    (hns : ¬ Group.IsSolvable G) (x t : G) (hx : orderOf x = p) (ht : orderOf t = 2)
    (hcent : ∀ a : ZMod p, a ≠ 0 → Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = p)
    (hfusion : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a))
    (hcoeff : ∀ a : ZMod p, a ≠ 0 → MonoidAlgebra.classMulCoeff G (ConjClasses.mk t)
      (ConjClasses.mk t) (ConjClasses.mk (x^a.val)) = v) :
    ∃ g : DegreeGraph n p k {χ : Irr G // χ ≠ Irr.one}, ∀ i, ∃ A : ℤ,
      (v : ℤ) * (g.degree (g.left i) : ℤ) * (g.degree (g.left i)+1 : ℕ) *
        (Nat.card (Subgroup.centralizer ({t} : Set G)) : ℤ)^2 =
      (n : ℤ) * ((g.degree (g.left i) : ℤ) - A)^2 := by
  classical
  obtain ⟨g,m,hdeg,hm,hone,he⟩ := exists_degreeGraph_with_restriction hp hpk hG x hx hcent hfusion
  refine ⟨g, fun i => ?_⟩
  let l := g.left i
  let b := g.right i
  let d := g.degree l
  let c := Nat.card (Subgroup.centralizer ({t} : Set G))
  have hstar (χ : Irr G) (a : ZMod p) : starRingEnd ℂ (χ (x^a.val)) = χ (x^a.val) := by
    calc
      _ = χ (x ^ (-a).val) := by simp only [hm,map_sum,map_mul,map_natCast,star_phase]
      _ = _ := by
        by_cases ha : a = 0
        · simp [ha]
        exact (χ.toClassFunction.apply_eq_of_isConj ((hfusion a (-a) ha (neg_ne_zero.mpr ha)).2 (Or.inr rfl))).symm
  have hlin := edge_weight_of_constant_column x m hm (rep p i) l b (hone i) (he i) (fun χ => χ t) 0 (by
    intro a ha
    have hdis : ¬ IsConj t (x ^ a.val) := by
      rintro ⟨g,hg⟩
      have hdiv := orderOf_pow_dvd (x := x) a.val
      rw [← SemiconjBy.orderOf_eq (g : G) hg, ht, hx] at hdiv
      rcases (Nat.dvd_prime (Fact.out : Nat.Prime p)).mp hdiv with h | h <;> omega
    have H := Irr.second_orthogonality t (x^a.val)
    rw [ite_eq_right hdis] at H
    simpa only [hstar] using H)
  have hquad := edge_weight_of_constant_column x m hm (rep p i) l b (hone i) (he i)
    (fun χ => (n : ℂ) * (χ t ^ 2 / χ 1)) ((v : ℂ) * (c : ℂ)^2) (by
      intro a ha
      have h := class_square_complex_moment t (x ^ a.val)
      simpa only [hG,hcoeff a ha,hstar] using h)
  obtain ⟨A,hA,_⟩ := involution_character_value hns l.val t (ht ▸ pow_orderOf_eq_one t)
  refine ⟨A, ?_⟩
  have hl : l.val 1 = (d : ℂ) := l.val.degreeNat_spec.trans (by rw [← hdeg l])
  have hb : b.val 1 = (d : ℂ) + 1 := by rw [b.val.degreeNat_spec, ← hdeg b, g.step i, Nat.cast_add, Nat.cast_one]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := g.min_degree l; dsimp [d]; omega)
  have hd1 : (d : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  change Irr.one t + l.val t - b.val t = 0 at hlin
  rw [Irr.one_apply, hA] at hlin
  have hB : b.val t = (A : ℂ)+1 := by linear_combination -hlin
  change (n : ℂ)*(Irr.one t ^ 2 / Irr.one 1) + n*(l.val t ^ 2 / l.val 1) -
    n*(b.val t ^ 2 / b.val 1) = (v : ℂ)*(c : ℂ)^2 at hquad
  rw [Irr.one_apply, Irr.one_apply, hA, hB, hl, hb] at hquad
  field_simp [hd,hd1] at hquad
  change (v : ℤ) * (d : ℤ) * (d+1 : ℕ) * (c : ℤ)^2 = (n : ℤ) * ((d : ℤ)-A)^2
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination -hquad

end Erdos1160.PairedPrime
