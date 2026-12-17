module

public import Erdos1160.SharedFiveSmallNormalizer
import Mathlib.GroupTheory.Perm.Centralizer

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.SeedFourteen

local instance fivePlaneOrderThreePrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance fivePlaneOrderThreePrime5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- An automorphism of order dividing three on a group of order twenty-five
fixes the whole group if it preserves a subgroup of order five. -/
theorem centralizes_five_plane_of_normalizes_line {G : Type} [Group G] [Finite G]
    (P L : Subgroup G) (hP : Nat.card P = 25) (hL : Nat.card L = 5) (hLP : L ≤ P)
    (u : G) (hu : orderOf u = 3) (hN : u ∈ normalizer (P : Set G)) (hM : u ∈ normalizer (L : Set G)) :
    u ∈ centralizer (P : Set G) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let : IsCyclic L := isCyclic_of_prime_card hL
  let t : normalizer (L : Set G) := ⟨u,hM⟩
  have ht : orderOf t = 3 := (Subgroup.orderOf_coe t).symm.trans hu
  let β := L.normalizerMonoidHom t
  have hβ : β = 1 := by
    have hd₁ := (orderOf_map_dvd L.normalizerMonoidHom t).trans ht.dvd
    have hd₂ := orderOf_dvd_natCard β
    rw [IsCyclic.card_mulAut,hL] at hd₂
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd₁ hd₂))
  let v : normalizer (P : Set G) := ⟨u,hN⟩
  let α := P.normalizerMonoidHom v
  let F := α.toMonoidHom.eqLocus (MonoidHom.id P)
  have hlf : L.subgroupOf P ≤ F := by
    intro x hx
    change α x = x
    apply Subtype.ext
    let z : L := ⟨x.val,hx⟩
    exact congrArg (fun a : L => (a : G)) (show β z = z by rw [hβ,MulAut.one_apply])
  have h25 := F.card_subgroup_dvd_card
  rw [hP] at h25
  have h5 := card_dvd_of_le hlf
  rw [Nat.card_congr (subgroupOfEquivOfLe hLP).toEquiv,hL] at h5
  let σ : Perm P := α.toEquiv
  have hσ : σ ^ 3 = 1 := by
    have hv : v ^ 3 = 1 := (show orderOf v = 3 from (Subgroup.orderOf_coe v).symm.trans hu) ▸ pow_orderOf_eq_one v
    have hα : α ^ 3 = 1 := by change (P.normalizerMonoidHom v)^3 = 1; rw [← map_pow,hv,map_one]
    exact congrArg MulEquiv.toEquiv hα
  have htype := Perm.cycleType_of_pow_prime_eq_one hσ
  have hfixed := σ.card_fixedPoints
  rw [htype,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,← Nat.card_eq_fintype_card (α := P),hP] at hfixed
  have hFcard : Nat.card F = Fintype.card (Function.fixedPoints σ) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.refl _)
  have hcases := (by decide : ∀ a ∈ (25 : ℕ).divisors, 5 ∣ a → a = 5 ∨ a = 25) _
    (Nat.mem_divisors.mpr ⟨h25,by decide⟩) h5
  have htop : F = ⊤ := F.eq_top_of_card_eq ((show Nat.card F = 25 by omega).trans hP.symm)
  intro x hx
  have hfix : α ⟨x,hx⟩ = ⟨x,hx⟩ := (show (⟨x,hx⟩ : P) ∈ F from htop ▸ mem_top _)
  have he : u*x*u⁻¹ = x := congrArg Subtype.val hfix
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

theorem not_twentyfive_dvd_centralizer_order_three_degree_twelve (u : Perm (Fin 12)) (hu : orderOf u = 3) :
    ¬25 ∣ Nat.card (centralizer ({u} : Set (Perm (Fin 12)))) := by
  have ht := Perm.cycleType_of_pow_prime_eq_one (hu ▸ pow_orderOf_eq_one u)
  have hh := u.sum_cycleType_le
  rw [ht,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin] at hh
  have hn : u.cycleType.card ≠ 0 := by
    intro h
    rw [Perm.card_cycleType_eq_zero.mp h,orderOf_one] at hu
    contradiction
  have hcases : u.cycleType.card = 1 ∨ u.cycleType.card = 2 ∨ u.cycleType.card = 3 ∨ u.cycleType.card = 4 := by omega
  rw [Perm.nat_card_centralizer,Fintype.card_fin,ht]
  rcases hcases with h | h | h | h <;> rw [h] <;> decide +kernel

end Erdos1160.SeedFourteen
