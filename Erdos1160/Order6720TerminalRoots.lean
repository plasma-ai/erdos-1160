module

public import Erdos1160.Order1716ElementCounts
import all Erdos1160.Order1716ElementCounts
import Erdos1160.Order1040InvolutionBudget
import Mathlib.Tactic.Group

/-!
# The square fibers of order-four elements at order 6720
-/

@[expose] public section

open Subgroup

namespace Erdos1160.Order6720

variable {G : Type*} [Group G] [Finite G]

theorem five_not_dvd_involution_centralizer (hG : Nat.card G=6720)
    (hC : ∀ P : Sylow 5 G, Nat.card (centralizer (P : Set G))=5) {t : G}
    (ht : orderOf t=2) : ¬ 5 ∣ Nat.card (centralizer ({t} : Set G)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact prime_not_dvd_involution_centralizer (by decide : ¬ 2∣5)
    (fun P => (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1344) hG (by decide)).1) hC ht

omit [Finite G] in
private theorem square_one_of_order_four_root {x y : G} (hx : orderOf x=4)
    (hr : ∀ u : G, u^2=x^2 → u=x ∨ u=x⁻¹) (hc : Commute x y) (hy : y^2=1) :
    y=1 ∨ y=x^2 := by
  have hx4 : x^4=1 := hx ▸ pow_orderOf_eq_one x
  rcases hr (x*y) (by rw [hc.mul_pow,hy,mul_one]) with h | h
  · exact Or.inl (mul_left_cancel (h.trans (mul_one x).symm))
  · right
    calc
      y = x⁻¹*(x*y) := by group
      _ = x⁻¹*x⁻¹ := by rw [h]
      _ = (x⁻¹*x⁻¹)*x^4 := by rw [hx4,mul_one]
      _ = x^2 := by group

/-- A root whose square has precisely the two inverse roots cannot have a
large centralizing 2-subgroup when every 2-element has order at most four. -/
theorem false_of_two_roots_and_centralizer {x : G} (hx : orderOf x=4)
    (hr : ∀ u : G, u^2=x^2 → u=x ∨ u=x⁻¹)
    (ho : ∀ u : G, orderOf u ∣ 64 → orderOf u=1 ∨ orderOf u=2 ∨ orderOf u=4)
    (hC : Nat.card (centralizer ({x} : Set G))=96 ∨ Nat.card (centralizer ({x} : Set G))=192) : False := by
  classical
  let C := centralizer ({x} : Set G)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Sylow 2 C := default
  have hK : Nat.card K=32 ∨ Nat.card K=64 := hC.elim
    (fun h => Or.inl (sylow_card_index_of_card_eq_prime_pow_mul K (a := 5) (k := 3) h (by decide)).1)
    (fun h => Or.inr (sylow_card_index_of_card_eq_prime_pow_mul K (a := 6) (k := 3) h (by decide)).1)
  let f (u : K) : G := (u.val : G)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hs : Set.range f ⊆ ({1,x^2,x,x⁻¹} : Set G) := by
    rintro y ⟨u,rfl⟩
    have hc : Commute x (f u) := (mem_centralizer_singleton_iff.mp u.val.property).symm
    have hd : orderOf (f u) ∣ 64 := by
      have he : orderOf (f u)=orderOf u := (orderOf_coe u.val).trans (orderOf_coe u)
      rw [he]
      apply (orderOf_dvd_natCard u).trans
      change Nat.card K ∣ 64
      rcases hK with h | h
      · rw [h]; decide
      · rw [h]
    have hfour (h : orderOf (f u)=4) : f u=x ∨ f u=x⁻¹ := by
      have hy4 : (f u)^4=1 := h ▸ pow_orderOf_eq_one (f u)
      have hy2 : (f u)^2≠1 := by
        intro hh
        have hd := orderOf_dvd_of_pow_eq_one hh
        rw [h] at hd
        exact (by decide : ¬ 4∣2) hd
      have hsq := (square_one_of_order_four_root hx hr (hc.pow_right 2)
        (by rw [← pow_mul]; exact hy4)).resolve_left hy2
      have hxy : (x*f u)^2=1 := by rw [hc.mul_pow,hsq,← pow_add]; exact (show x^4=1 from hx ▸ pow_orderOf_eq_one x)
      rcases square_one_of_order_four_root hx hr ((Commute.refl x).mul_right hc) hxy with he | he
      · right
        calc
          f u = x⁻¹*(x*f u) := by group
          _ = x⁻¹ := by rw [he,mul_one]
      · left
        exact mul_left_cancel (he.trans (pow_two x))
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rcases ho (f u) hd with h | h | h
    · exact Or.inl (orderOf_eq_one_iff.mp h)
    · rcases square_one_of_order_four_root hx hr hc (h ▸ pow_orderOf_eq_one (f u)) with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (hfour h))
  have hn := Set.ncard_le_ncard hs
  rw [Set.ncard_range_of_injective hf] at hn
  change Nat.card K ≤ _ at hn
  have h₁ := Set.ncard_insert_le (1 : G) ({x^2,x,x⁻¹} : Set G)
  have h₂ := Set.ncard_insert_le (x^2) ({x,x⁻¹} : Set G)
  have h₃ := Set.ncard_insert_le x ({x⁻¹} : Set G)
  rw [Set.ncard_singleton] at h₃
  omega

end Erdos1160.Order6720
