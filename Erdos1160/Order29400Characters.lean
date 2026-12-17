module

public import Erdos1160.InvertedSquareAction
public import Erdos1160.Order29400Seven
public import Erdos1160.Order29400Tests

/-!
# Exclusion of simple groups of order 29400

The character equations leave two possible orders of the centralizer
of a Sylow three-subgroup. In both cases its normalizer acts on a
Sylow seven-subgroup. A generator of order three fixes seven elements
and is conjugate to its inverse, which is impossible for this action.
-/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Order29400

attribute [local instance] threePrime sevenPrime

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

private theorem not_self (hG : Nat.card G = 29400) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 3 G)
    (hN : Nat.card (normalizer (P : Set G)) = 6) : False := by
  classical
  have hall (Q : Sylow 3 G) : Nat.card Q = 3 ∧ Nat.card (centralizer (Q : Set G)) = 3 ∧
      Nat.card (normalizer (Q : Set G)) = 3 * 2 := by
    obtain ⟨hQ, c, _, hc, hn⟩ := fusion.normalizer (by decide) (by decide) rfl (by decide) hG hns Q
    have he := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer, P.card_eq_index_normalizer,
      ← (normalizer (P : Set G)).card_mul_index] at he
    have hh := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) he
    rw [hN] at hh
    rw [hh] at hn
    exact ⟨hQ, by omega, hh⟩
  have rows := moment_rows_of_normalizer (t := 2) (p := 3) hG hns (by decide) (by decide) hall
    (fun _ => true) (fun _ _ => rfl)
  have hh := rows.single (A := degreeTable 29400) (by decide) rfl degree_one
    (fun _ _ _ _ => degree_mem hG (by decide) hns)
  exact Bool.false_ne_true (self.symm.trans hh)

omit [IsSimpleGroup G] in
private theorem inverted_generator (P : Sylow 3 G) (hP : Nat.card P = 3)
    (h : centralizer (P : Set G) < normalizer (P : Set G)) :
    ∃ x ∈ P, orderOf x = 3 ∧ zpowers x = P.toSubgroup ∧
      ∃ g ∈ normalizer (P : Set G), g * x * g⁻¹ = x⁻¹ := by
  classical
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  let x := u.val
  have hx : orderOf x = 3 := (Subgroup.orderOf_coe u).trans hu
  have hp : zpowers x = P.toSubgroup :=
    eq_of_le_of_card_ge (zpowers_le.mpr u.property) (by rw [Nat.card_zpowers, hx, hP])
  obtain ⟨g, hg, hn⟩ := IsConcreteLE.exists_of_lt h
  refine ⟨x, u.property, hx, hp, g, hg, ?_⟩
  have hm : g * x * g⁻¹ ∈ zpowers x := by
    rw [hp]
    exact (mem_set_normalizer_iff.mp hg x).mp u.property
  have hf : IsOfFinOrder x := orderOf_pos_iff.mp (by rw [hx]; decide)
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hf.mem_zpowers_iff_mem_range_orderOf.mp hm)
  rw [mem_range, hx] at hk
  interval_cases k
  · have ho : orderOf (g * x * g⁻¹) = 3 := ((MulAut.conj g).orderOf_eq x).trans hx
    rw [← he, pow_zero, orderOf_one] at ho
    contradiction
  · apply False.elim
    apply hn
    change g ∈ centralizer (P.toSubgroup : Set G)
    rw [← hp, zpowers_eq_closure, centralizer_closure]
    apply mem_centralizer_singleton_iff.mpr
    rw [pow_one] at he
    exact mul_inv_eq_iff_eq_mul.mp he.symm
  · rw [← he]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact (show x ^ 3 = 1 by rw [← hx, pow_orderOf_eq_one])

private theorem impossible (hG : Nat.card G = 29400) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 3 G) (hP : Nat.card P = 3)
    (hC : Nat.card (centralizer (P : Set G)) = 21 ∨ Nat.card (centralizer (P : Set G)) = 84)
    (hN : Nat.card (normalizer (P : Set G)) = 42 ∨ Nat.card (normalizer (P : Set G)) = 168)
    (hlt : centralizer (P : Set G) < normalizer (P : Set G)) : False := by
  obtain ⟨S, hs, hle, hd⟩ := seven_normalized hG hns P hP hC hN
  obtain ⟨x, hx, ho, hp, g, hg, hi⟩ := inverted_generator P hP hlt
  let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 7) hs
  let a : normalizer (S : Set G) := ⟨x, hle (le_normalizer hx)⟩
  let b : normalizer (S : Set G) := ⟨g, hle hg⟩
  let f := S.toSubgroup.normalizerMonoidHom
  apply inverted_square_action hs (f a) (f b)
  · rw [← map_pow, show a ^ 3 = 1 from Subtype.ext (show x ^ 3 = 1 by
      rw [← ho, pow_orderOf_eq_one]), map_one]
  · rw [← map_inv, ← map_mul, ← map_mul, ← map_inv]
    apply congrArg f
    apply Subtype.ext
    exact hi
  · let D := S.toSubgroup ⊓ centralizer (P : Set G)
    have he : {y : S | f a y = y} = (D.subgroupOf S.toSubgroup : Set S) := by
      ext y
      change f a y = y ↔ (y : G) ∈ S.toSubgroup ∧ (y : G) ∈ centralizer (P.toSubgroup : Set G)
      rw [← hp, zpowers_eq_closure, centralizer_closure, mem_centralizer_singleton_iff,
        and_iff_right (show (y : G) ∈ S.toSubgroup from y.property), Subtype.ext_iff]
      change x * (y : G) * x⁻¹ = (y : G) ↔ _
      rw [mul_inv_eq_iff_eq_mul, eq_comm]
    have hc : Nat.card D = 7 := by
      have h₁ := card_dvd_of_le (show D ≤ S.toSubgroup from inf_le_left)
      have h₂ := card_dvd_of_le (show D ≤ centralizer (P : Set G) from inf_le_right)
      rw [hs] at h₁
      have hh : Nat.card D ∣ 7 := by
        rcases hC with h | h <;> rw [h] at h₂ <;> exact Nat.dvd_gcd h₁ h₂
      exact Nat.dvd_antisymm hh hd
    change Nat.card {y : S | f a y = y} = 7
    rw [he]
    exact (Nat.card_congr (subgroupOfEquivOfLe (show D ≤ S.toSubgroup from
      inf_le_left)).toEquiv).trans hc

theorem simple_29400_eq_zero : gWith (fun G => IsSimpleGroup G) 29400 = 0 := by
  classical
  apply SeedFifteen.simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  have h₂ : 2 ∣ Nat.card G := by rw [hG]; decide
  obtain ⟨y, P, hy, hyC⟩ := select_sylow (G := G) (p := 3) h₂ (by rw [hG]; decide)
  obtain ⟨hP, c, hc, hC, hN⟩ := fusion.normalizer (by decide) (by decide) rfl (by decide) hG hns P
  by_cases he : c = 1
  · subst c
    exact not_self hG hns P hN
  have ht := test_of_full_normalizer (by decide) h₂ hns y P hy hyC hP hC hN he
  rw [hG] at ht
  have h := complements c hc he ht
  have hlt : centralizer (P : Set G) < normalizer (P : Set G) :=
    lt_of_le_of_ne (centralizer_le_normalizer _) (fun h' => by rw [h', hN] at hC; omega)
  exact impossible hG hns P hP (by omega) (by omega) hlt

end Erdos1160.Order29400

/-- info: 'Erdos1160.Order29400.simple_29400_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order29400.simple_29400_eq_zero
