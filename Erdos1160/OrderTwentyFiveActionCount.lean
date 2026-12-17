module

public import Erdos1160.OrderTwentyFiveActionInventory
import Erdos1160.PrimeSquareAndFifteen
import Erdos1160.PrimeOrderPermutationImages

/-! # Group counts from an order-twenty-five Sylow subgroup and two movers -/

@[expose] public section

open Equiv Subgroup Finset

namespace Erdos1160.OrderTwentyFiveActions

abbrev Cover (P : FiniteGrp.{0} → Prop) (n d q r : ℕ) :=
  ∀ G : FiniteGrp.{0}, Nat.card G = n → P G →
    (∃ f : G →* Perm (Fin d), Function.Injective f) ∧
    ∀ S : Sylow 5 G, Nat.card S = 25 ∧ ∃ t u : G,
      orderOf t = q ∧ orderOf u = r ∧ (S.toSubgroup ⊔ zpowers t) ⊔ zpowers u = ⊤

abbrev Movers (d q : ℕ) := {z : Perm (Fin d) // orderOf z = q}

theorem count (P : FiniteGrp.{0} → Prop) {n d q r : ℕ} (cover : Cover P n d q r) :
    gWith P n ≤ 2 * (d / 25 + 1) * (6 + d / 5).choose 6 *
      Nat.card (Movers d q) * Nat.card (Movers d r) := by
  classical
  let C := cls '' {A : FiniteGrp.{0} | Nat.card A = 25}
  let : Finite C := (classes_finite 25).to_subtype
  let := Fintype.ofFinite C
  have hrep (c : C) : ∃ A : FiniteGrp.{0}, Nat.card A = 25 ∧ cls A = c.val := c.property
  choose A hA hAc using hrep
  let V := Σ c : C, Inventory (A c) d
  let T := (V × Movers d q) × Movers d r
  let groupClass (t : T) := cls (FiniteGrp.of ↥((model (A t.1.1.1) t.1.1.2 ⊔ zpowers t.1.2.val) ⊔ zpowers t.2.val))
  have hsub : classesWith P n ⊆ Set.range groupClass := by
    rintro _ ⟨G, ⟨hG,hP⟩,rfl⟩
    obtain ⟨⟨ρ,hρ⟩,hS⟩ := cover G hG hP
    let S : Sylow 5 G := default
    obtain ⟨hs,t,u,ht,hu,hgen⟩ := hS S
    let S' := FiniteGrp.of S
    let c : C := ⟨cls S', S', hs, rfl⟩
    obtain ⟨m⟩ := (cls_eq_iff (A c) S').mp (hAc c)
    obtain ⟨v,F,hF,hm⟩ := exists_model (A c) S.toSubgroup hs m ρ hρ
    let x : Movers d q := ⟨F t,(orderOf_injective F hF t).trans ht⟩
    let y : Movers d r := ⟨F u,(orderOf_injective F hF u).trans hu⟩
    have he : F.range = (model (A c) v ⊔ zpowers x.val) ⊔ zpowers y.val := by
      rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, Subgroup.map_sup, hm,
        MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    exact ⟨⟨⟨⟨c,v⟩,x⟩,y⟩, ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr he)⟩).symm⟩
  have hcard : Nat.card V ≤ 2 * (d/25+1) * (6+d/5).choose 6 := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _c : C, (d/25+1)*(6+d/5).choose 6 := sum_le_sum fun c _ => card_inventory_le (A c) (hA c) d
      _ = Nat.card C * ((d/25+1)*(6+d/5).choose 6) := by simp [Nat.card_eq_fintype_card]
      _ = _ := by
        have hc : Nat.card C = g 25 := by rw [Nat.card_coe_set_eq]; rfl
        rw [hc, show g 25 = 2 from g_prime_sq Nat.prime_five, Nat.mul_assoc]
  have hT : Nat.card T ≤ 2 * (d/25+1) * (6+d/5).choose 6 * Nat.card (Movers d q) * Nat.card (Movers d r) := by
    rw [Nat.card_prod, Nat.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
  exact (Set.ncard_le_ncard hsub (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hT)

theorem count_prime_movers (P : FiniteGrp.{0} → Prop) {n d q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (cover : Cover P n d q r) :
    gWith P n ≤ 2 * (d/25+1) * (6+d/5).choose 6 *
      primeOrderPermutationCount d q * primeOrderPermutationCount d r :=
  (count P cover).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_prime_order_permutations_le d hq))
    (card_prime_order_permutations_le d hr))

theorem count_twenty_eight (P : FiniteGrp.{0} → Prop) {n : ℕ} (cover : Cover P n 28 2 2) :
    gWith P n ≤ 560225967034689016562949873452613432 :=
  (count_prime_movers P Nat.prime_two Nat.prime_two cover).trans_eq (by decide +kernel)

theorem count_twenty_one (P : FiniteGrp.{0} → Prop) {n : ℕ} (cover : Cover P n 21 7 2) :
    gWith P n ≤ 1255924799409625671802674240000 :=
  (count_prime_movers P (by decide : Nat.Prime 7) Nat.prime_two cover).trans_eq (by decide +kernel)

theorem count_twelve (P : FiniteGrp.{0} → Prop) {n : ℕ} (cover : Cover P n 12 7 7) :
    gWith P n ≤ 18209724825600 :=
  (count_prime_movers P (by decide : Nat.Prime 7) (by decide : Nat.Prime 7) cover).trans_eq (by decide +kernel)

theorem count_forty_two (P : FiniteGrp.{0} → Prop) {n : ℕ} (cover : Cover P n 42 2 1) :
    gWith P n ≤ 41802719116947738748455533408532 := by
  have h1 : Nat.card (Movers 42 1) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => Subtype.ext
      ((orderOf_eq_one_iff.mp x.property).trans (orderOf_eq_one_iff.mp y.property).symm)⟩
  exact (count P cover).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_prime_order_permutations_le 42 Nat.prime_two))
    h1).trans_eq (by decide +kernel))

end Erdos1160.OrderTwentyFiveActions
