module

public import Erdos1160.Order16380FixedSylow
import all Erdos1160.Order1040InvolutionBudget
import Erdos1160.Order1680SimpleNormalizers

public section

open Subgroup MulAction
namespace Erdos1160.Order16380

local instance marksPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance marksPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩
variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

private theorem exists_mark (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) (P : Sylow 13 G) :
    ∃ t : G, orderOf t = 2 ∧ t ∈ centralizer (P : Set G) := by
  obtain ⟨hP, _, hn⟩ := thirteen hG hns P
  have hd := two_dvd_centralizer hG P hP (hn ▸ (by decide : 4 ∣ 156))
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 2 hd
  exact ⟨t, (Subgroup.orderOf_coe t).trans ht, t.property⟩

/-- An element centralizing an involution must normalize its unique fixed Sylow subgroup. -/
theorem involution_centralizer_dvd (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G)
    {u : G} (hu : orderOf u = 2) : Nat.card (centralizer ({u} : Set G)) ∣ 156 := by
  let P : Sylow 13 G := default
  obtain ⟨t, ht, hc⟩ := exists_mark hG hns P
  have hfix := Sylow.smul_eq_iff_mem_normalizer.mpr (centralizer_le_normalizer _ hc)
  have hle : centralizer ({t} : Set G) ≤ normalizer (P : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    apply fixed_unique hG hns P ht hc
    rw [← mul_smul, (mem_centralizer_singleton_iff.mp hg).symm, mul_smul, hfix]
  rw [card_centralizer_eq_of_isConj (involutions_conj hG hu ht), ← (thirteen hG hns P).2.2]
  exact card_dvd_of_le hle

private theorem centralizing_of_normalizing (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 13 G) {u : G} (hu : orderOf u = 2) (huN : u ∈ normalizer (P : Set G)) :
    u ∈ centralizer (P : Set G) := by
  obtain ⟨t, ht, hc⟩ := exists_mark hG hns P
  obtain ⟨g, hg⟩ := isConj_iff.mp (involutions_conj hG ht hu)
  have hfix : t • (g⁻¹ • P) = g⁻¹ • P := by
    apply (MulAction.toPerm g).injective
    change g • (t • (g⁻¹ • P)) = g • (g⁻¹ • P)
    rw [← mul_smul, ← mul_smul, hg, smul_inv_smul, Sylow.smul_eq_iff_mem_normalizer.mpr huN]
  have hgN := Sylow.smul_eq_iff_mem_normalizer.mp (fixed_unique hG hns P ht hc _ hfix)
  have hback : MulAut.conj g⁻¹ u = t := by rw [← hg]; simp [mul_assoc]
  apply mem_centralizer_iff.mpr
  intro x hx
  have hx' : MulAut.conj g⁻¹ x ∈ P := (mem_normalizer_iff.mp hgN x).mp hx
  apply (MulAut.conj g⁻¹).injective
  rw [map_mul, map_mul, hback]
  exact mem_centralizer_iff.mp hc _ hx'

theorem thirteen_centralizer (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) (P : Sylow 13 G) :
    Nat.card (centralizer (P : Set G)) = 52 := by
  let N := normalizer (P : Set G)
  obtain ⟨hP, _, hN⟩ := thirteen hG hns P
  let S : Sylow 2 N := default
  have hS : Nat.card S = 4 := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 39) hN (by decide)).1
  have hle : S.toSubgroup.map N.subtype ≤ centralizer (P : Set G) := by
    rintro _ ⟨x, hx, rfl⟩
    change (x : G) ∈ centralizer (P : Set G)
    by_cases he : (x : G) = 1
    · rw [he]; exact one_mem _
    have hz : orderOf (x : G) ∣ 4 := (Subgroup.orderOf_coe x).symm ▸ hS ▸ S.toSubgroup.orderOf_dvd_natCard hx
    have hx2 := sq_eq_one_of_fourth_eq_one hG _ (orderOf_dvd_iff_pow_eq_one.mp hz)
    exact centralizing_of_normalizing hG hns P (orderOf_eq_prime hx2 he) x.property
  have hfour := card_dvd_of_le hle
  rw [card_map_of_injective N.subtype_injective, hS] at hfour
  obtain ⟨hm, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hN] at hm
  have ht : ∀ a ∈ (156 : ℕ).divisors, ∀ b ∈ (12 : ℕ).divisors,
      a * b = 156 → 1 < b → 4 ∣ a → 13 ∣ a → a = 52 := by decide +kernel
  let : IsCyclic P := isCyclic_of_prime_card hP
  have h13 : 13 ∣ Nat.card (centralizer (P : Set G)) := by
    have hd := card_dvd_of_le P.le_centralizer
    rwa [hP] at hd
  exact ht _ (Nat.mem_divisors.mpr ⟨hm ▸ dvd_mul_right _ _, by decide⟩) _
    (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hm hgt hfour h13

end Erdos1160.Order16380
