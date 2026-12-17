module

public import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160

/-- Each possible marked subgroup and pair of prime-order generators specify at most one isomorphism class. -/
theorem gWith_simple_le_subgroup_marks_two_generators_of_mark_dvd {n q u : ℕ} {A B : Type} [Group A] [Finite A] [Finite B]
    (hq : q.Prime) (hqG : q ∣ n) (V : B → Subgroup A)
    (ht : ∀ d ∈ n.divisors, u ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < u * q * q)
    (hmark : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n →
      ∃ P : Subgroup G, Nat.card P = u ∧ ∃ j : G →* A, Function.Injective j ∧ ∃ b, P.map j = V b) :
    gWith (fun G => IsSimpleGroup G) n ≤ Nat.card B * Nat.card {z : A // orderOf z = q} ^ 2 := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let X := {z : A // orderOf z = q}
  let model (t : B × (X × X)) := cls (FiniteGrp.of
    ↥((V t.1 ⊔ zpowers t.2.1.val) ⊔ zpowers t.2.2.val))
  have hsub : classesWith (fun G => IsSimpleGroup G) n ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
    let : IsSimpleGroup G := hi
    obtain ⟨P, hu, j, hj, b, hmark⟩ := hmark G hi hG
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ hqG)
    have step (H : Subgroup G) : ∃ y : G, orderOf y = q ∧
        (H ⊔ zpowers y = ⊤ ∨ Nat.card H * q ≤ Nat.card ↥(H ⊔ zpowers y)) := by
      by_cases he : H = ⊤
      · exact ⟨x, hx, Or.inl (by rw [he, top_sup_eq])⟩
      obtain ⟨y, hy, hn⟩ := prime_order_outside hq x hx H he
      exact ⟨y, hy, Or.inr (card_mul_prime_le_of_adjoin hq le_sup_left hy hn ((show zpowers y ≤ H ⊔ zpowers y from le_sup_right) (mem_zpowers y)))⟩
    obtain ⟨y, hy, h₁⟩ := step P
    let K := P ⊔ zpowers y
    obtain ⟨z, hz, h₂⟩ := step K
    let L := K ⊔ zpowers z
    have htop : L = ⊤ := by
      by_contra hne
      have hnK : K ≠ ⊤ := fun he => hne (by simp [L, he])
      have hlow := (Nat.mul_le_mul_right q (h₁.resolve_left hnK)).trans (h₂.resolve_left hne)
      rw [hu] at hlow
      have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L.normalCore).resolve_right
        (fun he => hne (top_le_iff.mp (he ▸ L.normalCore_le)))
      have hfct := card_core_quotient_dvd_factorial L
      rw [← Subgroup.index_eq_card, hc, Subgroup.index_bot, hG, L.index_eq_card_div, hG] at hfct
      have hPL : P ≤ L := (show P ≤ K from le_sup_left).trans le_sup_left
      have hdiv : u ∣ Nat.card L := hu ▸ Subgroup.card_dvd_of_le hPL
      have htest := ht _ (Nat.mem_divisors.mpr ⟨hG ▸ L.card_subgroup_dvd_card, hG ▸ Nat.card_pos.ne'⟩) hdiv
        ((Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne)).trans_eq (card_top.trans hG)) (fun _ => hfct)
      exact htest.not_ge hlow
    let t : X × X := (⟨j y, (orderOf_injective j hj _).trans hy⟩, ⟨j z, (orderOf_injective j hj _).trans hz⟩)
    have hm := congrArg (Subgroup.map j) htop
    change ((P ⊔ zpowers y) ⊔ zpowers z).map j = (⊤ : Subgroup G).map j at hm
    rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
      hmark, ← MonoidHom.range_eq_map] at hm
    exact ⟨(b, t), ((cls_eq_iff G _).mpr ⟨(MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hm.symm)⟩).symm⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card (B × (X × X)) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = _ := by rw [Nat.card_prod, Nat.card_prod, pow_two]

/-- The order test may also ignore the divisor supplied by the marked subgroup. -/
theorem gWith_simple_le_subgroup_marks_two_generators {n q u : ℕ} {A B : Type} [Group A] [Finite A] [Finite B]
    (hq : q.Prime) (hqG : q ∣ n) (V : B → Subgroup A)
    (ht : ∀ d ∈ n.divisors, d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < u * q * q)
    (hmark : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n →
      ∃ P : Subgroup G, Nat.card P = u ∧ ∃ j : G →* A, Function.Injective j ∧ ∃ b, P.map j = V b) :
    gWith (fun G => IsSimpleGroup G) n ≤ Nat.card B * Nat.card {z : A // orderOf z = q} ^ 2 :=
  gWith_simple_le_subgroup_marks_two_generators_of_mark_dvd hq hqG V (fun d hd _ => ht d hd) hmark

end Erdos1160
