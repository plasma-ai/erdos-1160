module

public import Erdos1160.Order20160Inventory

/-! # Inversion in the Sylow three-normalizer -/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160.Order20160

set_option maxHeartbeats 2400000

local instance primeThreeReal : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem exists_inverted (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 20160)
    (h : ∀ H : Subgroup G, H ≠ ⊤ → Nat.card H ≤ 360) (P : Sylow 3 G) :
    ∃ x ∈ P, x ≠ (1 : G) ∧ ∃ g : G, g * x * g⁻¹ = x⁻¹ := by
  have hp := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 2240) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hp
  let N := normalizer (P : Set G)
  let M := P.toSubgroup.subgroupOf N
  have hN : Nat.card N = 72 := by
    have he := N.card_mul_index
    rw [← P.card_eq_index_normalizer, three_exact G hG h, hG] at he
    omega
  have hM : Nat.card M = 9 :=
    (Nat.card_congr (subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans hp
  have hi : M.index = 8 := by
    have he := M.card_mul_index
    rw [hM, hN] at he
    omega
  let : M.Normal := (normal_subgroupOf_iff_le_normalizer P.le_normalizer).mpr le_rfl
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hp]; decide)
  let x : G := y.val
  have hx : x ∈ P := y.property
  have hx' : x ≠ 1 := by
    have ho : orderOf x = 3 := (orderOf_coe y).trans hy
    intro he
    rw [he, orderOf_one] at ho
    contradiction
  by_contra! hno
  have hs (g : G) (hg : g ∈ N) (he : g ^ 2 * x * (g ^ 2)⁻¹ = x) :
      g * x * g⁻¹ = x := by
    let z := x⁻¹ * (g * x * g⁻¹)
    have hz : z ∈ P := P.mul_mem (P.inv_mem hx) ((mem_normalizer_iff.mp hg) x |>.mp hx)
    have hinv : g * z * g⁻¹ = z⁻¹ := by
      unfold z
      calc
        _ = (g * x * g⁻¹)⁻¹ * (g ^ 2 * x * (g ^ 2)⁻¹) := by group
        _ = _ := by rw [he]; group
    have hone : z = 1 := by
      by_contra hn
      exact hno z hz hn g hinv
    exact (inv_mul_eq_one.mp hone).symm
  have hproper : P.toSubgroup ≠ ⊤ := by
    intro he
    rw [he, card_top, hG] at hp
    contradiction
  apply hx'
  apply eq_one_of_centralizes_abelian_sylow_normalizer P hproper hx
  apply mem_centralizer_iff.mpr
  intro g hg
  have h8 : g ^ 8 ∈ P := by
    have hm := M.pow_index_mem (⟨g, hg⟩ : N)
    rwa [hi] at hm
  have he : g ^ 8 * x * (g ^ 8)⁻¹ = x :=
    mul_inv_eq_iff_eq_mul.mpr (congrArg Subtype.val (mul_comm (⟨g ^ 8, h8⟩ : P) y))
  have h4 := hs (g ^ 4) (N.pow_mem hg 4) (by rw [← pow_mul]; exact he)
  have h2 := hs (g ^ 2) (N.pow_mem hg 2) (by rw [← pow_mul]; exact h4)
  exact mul_inv_eq_iff_eq_mul.mp (hs g hg h2)

end Erdos1160.Order20160
