module

public import Erdos1160.OrderEightyOneKernel
public import Erdos1160.SimplePrimeGenerationRank
import Erdos1160.SylowCore

@[expose] public section

open Subgroup

namespace Erdos1160.Order12960

private theorem proper_overgroup_orders {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 12960) (P : Sylow 5 G) (hM : Nat.card (normalizer (P : Set G)) = 10)
    (J : Subgroup G) (hle : normalizer (P : Set G) ≤ J) (hne : J ≠ ⊤) :
    Nat.card J = 10 ∨ Nat.card J = 60 ∨ Nat.card J = 160 ∨ Nat.card J = 360 ∨ Nat.card J = 810 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let M := normalizer (P : Set G)
  have hP := P.le_normalizer.trans hle
  let R := P.subtype hP
  have hRN : normalizer (R : Set J) = M.subgroupOf J := (subgroupOf_normalizer_eq hP).symm
  have he := (normalizer (R : Set J)).card_mul_index
  rw [← R.card_eq_index_normalizer, hRN, Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv, hM] at he
  have hd := J.card_subgroup_dvd_card
  rw [hG] at hd
  have hb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal J.normalCore).resolve_right
    (fun ht => hne (top_le_iff.mp (ht ▸ J.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial J
  rw [← index_eq_card, hb, index_bot, hG] at hf
  have hi : 9 ≤ J.index := by
    by_contra! hl
    exact (by decide : ¬ 12960 ∣ Nat.factorial 8)
      (hf.trans (Nat.factorial_dvd_factorial (by omega)))
  have ht : ∀ k ∈ (12960 : ℕ).divisors, k * 9 ≤ 12960 → k / 10 ≡ 1 [MOD 5] →
      10 ∣ k → k = 10 ∨ k = 60 ∨ k = 160 ∨ k = 360 ∨ k = 810 := by decide +kernel
  apply ht _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) ((Nat.mul_le_mul_left _ hi).trans_eq (J.card_mul_index.trans hG))
  · rw [show Nat.card J / 10 = Nat.card (Sylow 5 J) by omega]
    exact card_sylow_modEq_one 5 J
  · exact ⟨_, he.symm⟩

/-- The order-ten normalizer, a subgroup of order nine, and one conjugate of a central
Sylow three element generate the full group. -/
theorem large_five_generators {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 12960) (P : Sylow 5 G) (hM : Nat.card (normalizer (P : Set G)) = 10)
    (A : Sylow 3 G) (hA : Nat.card A = 81) :
    ∃ (D : Subgroup G) (u y : G), Nat.card D = 9 ∧ D ≤ A.toSubgroup ∧ u ∈ D ∧
      A.toSubgroup ≤ centralizer {u} ∧ IsConj u y ∧ (normalizer (P : Set G) ⊔ D) ⊔ zpowers y = ⊤ := by
  obtain ⟨C,hC,hCZ⟩ := exists_central_order_three_of_card_eighty_one hA
  obtain ⟨D₀,hD₀,hCD⟩ := Sylow.exists_subgroup_card_pow_prime_le (G := A) 3
    (n := 1) (m := 2) (by rw [hA]; decide) C hC (by decide)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := C) 3 (by rw [hC])
  let D := D₀.map A.toSubgroup.subtype
  let u : G := ((z.val : A) : G)
  have hD : Nat.card D = 9 := (Subgroup.card_map_of_injective A.toSubgroup.subtype_injective).trans hD₀
  have huD : u ∈ D := ⟨z.val, hCD z.property, rfl⟩
  have hu : orderOf u = 3 := (orderOf_injective A.toSubgroup.subtype A.toSubgroup.subtype_injective z.val).trans
    ((orderOf_injective C.subtype C.subtype_injective z).trans hz)
  have hDA : D ≤ A.toSubgroup := by rintro _ ⟨a,_,rfl⟩; exact a.property
  have hCen : A.toSubgroup ≤ centralizer {u} := by
    intro x hx
    rw [mem_centralizer_iff]
    intro w hw
    obtain rfl : w = u := Set.mem_singleton_iff.mp hw
    have hc := (mem_center_iff.mp (hCZ z.property)) (⟨x,hx⟩ : A)
    exact (congrArg Subtype.val hc).symm
  let M := normalizer (P : Set G)
  let J := M ⊔ D
  have hmax (L : Subgroup G) (hJL : J ≤ L) (hproper : L ≠ ⊤) :
      Nat.card L = 360 ∨ Nat.card L = 810 := by
    have h := proper_overgroup_orders hG P hM L (le_sup_left.trans hJL) hproper
    have hd := Subgroup.card_dvd_of_le (show D ≤ L from le_sup_right.trans hJL)
    rw [hD] at hd
    omega
  by_cases htop : J = ⊤
  · exact ⟨D,u,u,hD,hDA,huD,hCen,IsConj.refl _,by change J ⊔ _ = ⊤; rw [htop,top_sup_eq]⟩
  have hb := (IsSimpleGroup.eq_bot_or_eq_top_of_normal J.normalCore).resolve_right
    (fun ht => htop (top_le_iff.mp (ht ▸ J.normalCore_le)))
  have hnon : ∃ t : G, (MulAut.conj t) u ∉ J := by
    by_contra! h
    have hu' : u ∈ J.normalCore := h
    rw [hb, Subgroup.mem_bot] at hu'
    rw [hu', orderOf_one] at hu
    omega
  obtain ⟨g,hg⟩ := hnon
  let y := (MulAut.conj g) u
  let L := J ⊔ zpowers y
  have htop' : L = ⊤ := by
    by_contra hl
    have hd := Subgroup.card_dvd_of_le (show J ≤ L from le_sup_left)
    have hyL : y ∈ L := (show zpowers y ≤ L from le_sup_right) (mem_zpowers y)
    have hlt : Nat.card J < Nat.card L := Subgroup.card_lt_of_lt
      (lt_of_le_of_ne le_sup_left (fun he => hg (he.symm ▸ hyL)))
    rcases hmax J le_rfl htop with hj | hj <;> rcases hmax L le_sup_left hl with h | h <;> simp_all
  exact ⟨D,u,y,hD,hDA,huD,hCen,isConj_iff.mpr ⟨g,rfl⟩,htop'⟩

end Erdos1160.Order12960
