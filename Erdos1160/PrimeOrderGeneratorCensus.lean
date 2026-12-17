module

public import Erdos1160.SimplePrimeGenerationRank
public import Erdos1160.SylowCore
import Erdos1160.SimpleSylowDivisorSolvability
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.PiSimpleOuterAutomorphismOrder

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- A proper subgroup at the last step restricts the size of a generating
set consisting entirely of elements of a prescribed prime order. -/
theorem exists_generators_of_prime_order_test {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p r n : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) (hG : Nat.card G = n) (hr : 0 < r)
    (ht : ∀ d ∈ n.divisors, p ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < p ^ r) :
    ∃ T : Finset G, T.card ≤ r ∧ (∀ x ∈ T, orderOf x = p) ∧ closure (T : Set G) = ⊤ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
  have step (k : ℕ) : ∃ T : Finset G, T.card ≤ k ∧ (∀ y ∈ T, orderOf y = p) ∧
      (closure (T : Set G) = ⊤ ∨ p ^ k ≤ Nat.card (closure (T : Set G))) := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨T, hT, ho, hs⟩ := ih
      let H := closure (T : Set G)
      by_cases he : H = ⊤
      · exact ⟨T, hT.trans (Nat.le_succ _), ho, Or.inl he⟩
      obtain ⟨y, hy, hn⟩ := prime_order_outside hp x hx H he
      let U := insert y T
      let K := closure (U : Set G)
      have hHK : H ≤ K := closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
      have hK : y ∈ K := subset_closure (mem_insert_self _ _)
      refine ⟨U, (card_insert_le _ _).trans (by omega), ?_, Or.inr ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | h
        · exact hy
        · exact ho _ h
      · rw [pow_succ]
        exact (Nat.mul_le_mul_right p (hs.resolve_left he)).trans (card_mul_prime_le_of_adjoin hp hHK hy hn hK)
  obtain ⟨T, hT, ho, hs⟩ := step r
  refine ⟨T, hT, ho, ?_⟩
  by_contra he
  let H := closure (T : Set G)
  have hlow := hs.resolve_left he
  have hTne : T.Nonempty := by
    by_contra! hnil
    rw [hnil] at hlow
    simp only [coe_empty, Subgroup.closure_empty, card_bot] at hlow
    exact (not_le_of_gt (one_lt_pow₀ hp.one_lt hr.ne')) hlow
  obtain ⟨z, hz⟩ := hTne
  let y : H := ⟨z, subset_closure hz⟩
  have hdH : p ∣ Nat.card H := ((Subgroup.orderOf_coe y).symm.trans (ho z hz)) ▸ orderOf_dvd_natCard y
  have hlt : Nat.card H < n := (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq (card_top.trans hG)
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun ht => he (top_le_iff.mp (ht ▸ H.normalCore_le)))
  have hfac := card_core_quotient_dvd_factorial H
  rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG, H.index_eq_card_div, hG] at hfac
  have htest := ht _ (Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, hG ▸ Nat.card_pos.ne'⟩)
    hdH hlt (fun _ => hfac)
  exact htest.not_ge hlow

/-- An automorphism preserves order, so its image on prime-order generators
has at most one choice for each prime-order element of the group. -/
theorem card_mulAut_le_prime_order_generator_choices {G : Type*} [Group G] [Finite G]
    {p r : ℕ} (T : Finset G) (hT : T.card ≤ r) (ho : ∀ x ∈ T, orderOf x = p)
    (hgen : closure (T : Set G) = ⊤) (hx : ∃ x : G, orderOf x = p) :
    Nat.card (MulAut G) ≤ Nat.card {x : G // orderOf x = p} ^ r := by
  classical
  let X := {x : G // orderOf x = p}
  let f (a : MulAut G) (t : T) : X := ⟨a t.val, (a.orderOf_eq t.val).trans (ho _ t.property)⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he : a.toMonoidHom = b.toMonoidHom := MonoidHom.eq_of_eqOn_dense hgen
      (fun x hx => congrArg Subtype.val (congrFun hab ⟨x, hx⟩))
    exact MulEquiv.ext (fun x => DFunLike.congr_fun he x)
  obtain ⟨y, hy⟩ := hx
  let : Nonempty X := ⟨⟨y, hy⟩⟩
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_right (Nat.card_pos (α := X)) hT)

/-- Counting all elements inside all Sylow subgroups bounds the number of
possible images of a generator of order p. -/
theorem card_prime_order_elements_le_sylow_mul {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = q) :
    Nat.card {x : G // orderOf x = p} ≤ Nat.card (Sylow p G) * (q - 1) := by
  classical
  let X := {x : G // orderOf x = p}
  have hex (x : X) : ∃ P : Sylow p G, x.val ∈ P := by
    have hh : IsPGroup p (zpowers x.val) :=
      IsPGroup.of_card (n := 1) ((Nat.card_zpowers x.val).trans (x.property.trans (pow_one _).symm))
    obtain ⟨P, hle⟩ := hh.exists_le_sylow
    exact ⟨P, hle (mem_zpowers _)⟩
  let Y := Σ P : Sylow p G, {z : P // z ≠ 1}
  have hne (x : X) : x.val ≠ 1 := by
    intro he
    have h := x.property
    rw [he, orderOf_one] at h
    exact (Fact.out : p.Prime).ne_one h.symm
  let f (x : X) : Y := ⟨(hex x).choose, ⟨x.val, (hex x).choose_spec⟩,
    fun he => hne x (congrArg Subtype.val he)⟩
  have hi : Function.Injective f := fun x y he =>
    Subtype.ext (congrArg (fun a : Y => (a.2.val : G)) he)
  have hlocal (P : Sylow p G) : Nat.card {z : P // z ≠ 1} = q - 1 := by
    let s : Set P := {1}
    have h := Set.ncard_compl s
    rw [Set.ncard_singleton, hP] at h
    exact h
  let : Fintype (Sylow p G) := Fintype.ofFinite _
  let (P : Sylow p G) : Fintype {z : P // z ≠ 1} := Fintype.ofFinite _
  have hh := Nat.card_le_card_of_injective f hi
  rw [show Y = (Σ P : Sylow p G, {z : P // z ≠ 1}) from rfl,
    Nat.card_eq_fintype_card (α := Σ P : Sylow p G, {z : P // z ≠ 1}), Fintype.card_sigma] at hh
  simpa only [← Nat.card_eq_fintype_card, hlocal, sum_const, card_univ, Fintype.card_eq_nat_card,
    nsmul_eq_mul, Nat.cast_id] using hh

/-- The Sylow divisor test bounds the possible images of prime-order generators. -/
theorem card_mulAut_le_of_prime_order_generator_test {n p q r M : ℕ}
    (hp : p.Prime) (hn : n = p * q) (hpq : ¬ p ∣ q) (hr : 0 < r)
    (ht : ∀ d ∈ n.divisors, p ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < p ^ r)
    (hs : ∀ d ∈ q.divisors, d ≡ 1 [MOD p] → ¬ (n / d).Coprime (p - 1) → d ≤ M)
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
    Nat.card (MulAut G) ≤ (M * (p - 1)) ^ r := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have dG : p ∣ Nat.card G := ⟨q, hG.trans hn⟩
  obtain ⟨T, hT, ho, he⟩ := exists_generators_of_prime_order_test hp dG hG hr ht
  have h := card_mulAut_le_prime_order_generator_choices T hT ho he
    (exists_prime_orderOf_dvd_card' (G := G) p dG)
  have hP (P : Sylow p G) : Nat.card P = p ∧ P.index = q := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := q)
      (by simpa using hG.trans hn) hpq
  let P : Sylow p G := default
  let d := Nat.card (Sylow p G)
  let N := normalizer (P : Set G)
  have hN : Nat.card N = n / d := by
    have hmul : Nat.card N * d = n := by
      rw [show d = N.index from P.card_eq_index_normalizer, card_mul_index, hG]
    rw [← hmul, Nat.mul_div_cancel _ (Nat.card_pos (α := Sylow p G))]
  have hM := hs d (Nat.mem_divisors.mpr ⟨(hP P).2 ▸ P.card_dvd_index,
    (hP P).2 ▸ P.toSubgroup.index_ne_zero_of_finite⟩) (card_sylow_modEq_one p G)
    (fun hh => false_of_coprime_prime_sylow_normalizer hns P (hP P).1 (hN.symm ▸ hh))
  exact h.trans (Nat.pow_le_pow_left ((card_prime_order_elements_le_sylow_mul (fun Q => (hP Q).1)).trans
    (Nat.mul_le_mul_right _ hM)) _)

end Erdos1160
