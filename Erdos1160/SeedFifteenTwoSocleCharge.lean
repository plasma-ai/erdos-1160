module

public import Erdos1160.SeedFifteenTwoSocleLifts

/-! # The eight nonzero two-socle charges in the exponent-fifteen interval -/

public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen
namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

@[expose] def twoSocleOrders : Finset ℕ := {18000,20160,21600,25200,28224,28800,30240,32400}

@[expose] def twoSocleRowCharge (n : ℕ) : ℕ :=
  if n = 18000 then 450008 else
  if n = 20160 then 9712687978119259938128 else
  if n = 21600 then 1912660 else
  if n = 25200 then 3608 else
  if n = 28224 then 1960000 else
  if n = 28800 then 15969599073812992 else
  if n = 30240 then 9712687978119172166960 else
  if n = 32400 then 7756624 else
  0

theorem pair_orders_of_dvd {a b n : ℕ} (ha : a ∈ pairFactorOrders) (hb : b ∈ pairFactorOrders)
    (hd : a*b ∣ n) (lo : 16384 < n) (hi : n ≤ 32768) : n ∈ twoSocleOrders := by
  obtain ⟨k,rfl⟩ := hd
  have h60 : ∀ i ∈ pairFactorOrders, 60 ≤ i := by decide +kernel
  have hlow := Nat.mul_le_mul (h60 _ ha) (h60 _ hb)
  have hk := Nat.mul_le_mul_right k hlow
  have h10 : k ∈ range 10 := mem_range.mpr (by omega)
  have test : ∀ a ∈ pairFactorOrders, ∀ b ∈ pairFactorOrders, ∀ k ∈ range 10,
      16384 < a*b*k → a*b*k ≤ 32768 → a*b*k ∈ twoSocleOrders := by decide +kernel
  exact test a ha b hb k h10 lo hi

theorem twoSocleLiftCharge_eq_zero {n : ℕ} (lo : 16384 < n) (hi : n ≤ 32768)
    (hne : n ∉ twoSocleOrders) : twoSocleLiftCharge n = 0 := by
  have he : pairIndices n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi'
    obtain ⟨hm,hp⟩ := mem_filter.mp hi'
    obtain ⟨hfac,hd⟩ := mem_product.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hfac).1
    have hdvd := Nat.dvd_of_mem_divisors (socleFactoredDivisors_eq n ▸ hd)
    exact hne (pair_orders_of_dvd ha hb (hp.trans hdvd) lo hi)
  simp [twoSocleLiftCharge,he]

private theorem twoSocle_charge_18000 : twoSocleLiftCharge 18000 = 450008 := by decide +kernel

private theorem twoSocle_charge_20160 : twoSocleLiftCharge 20160 = 9712687978119259938128 := by decide +kernel

private theorem twoSocle_charge_21600 : twoSocleLiftCharge 21600 = 1912660 := by decide +kernel

private theorem twoSocle_charge_25200 : twoSocleLiftCharge 25200 = 3608 := by decide +kernel

private theorem twoSocle_charge_28224 : twoSocleLiftCharge 28224 = 1960000 := by decide +kernel

private theorem twoSocle_charge_28800 : twoSocleLiftCharge 28800 = 15969599073812992 := by decide +kernel

private theorem twoSocle_charge_30240 : twoSocleLiftCharge 30240 = 9712687978119172166960 := by decide +kernel

private theorem twoSocle_charge_32400 : twoSocleLiftCharge 32400 = 7756624 := by decide +kernel

theorem twoSocleLiftCharge_eq_row {n : ℕ} (lo : 16384 < n) (hi : n ≤ 32768) :
    twoSocleLiftCharge n = twoSocleRowCharge n := by
  by_cases h : n ∈ twoSocleOrders
  · simp only [twoSocleOrders,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact twoSocle_charge_18000
    · exact twoSocle_charge_20160
    · exact twoSocle_charge_21600
    · exact twoSocle_charge_25200
    · exact twoSocle_charge_28224
    · exact twoSocle_charge_28800
    · exact twoSocle_charge_30240
    · exact twoSocle_charge_32400
  · rw [twoSocleLiftCharge_eq_zero lo hi h]
    simp only [twoSocleOrders,mem_insert,mem_singleton,not_or] at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
    simp [twoSocleRowCharge,h1,h2,h3,h4,h5,h6,h7,h8]

theorem nonsolvable_le_single_socle_add_row {n : ℕ} (lo : 16384 < n) (hi : n ≤ 32768) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith HasSimpleRadicalSocle n + twoSocleRowCharge n :=
  (nonsolvable_le_single_socle_add_pair_charge (by omega) hi).trans_eq
    (congrArg (gWith HasSimpleRadicalSocle n + ·) (twoSocleLiftCharge_eq_row lo hi))

theorem nonsolvable_socle_lift_bound {n fuel : ℕ} (lo : 16384 < n) (hi : n ≤ 32768)
    (S : Finset ℕ) (A C : ℕ → ℕ)
    (hclass : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H → Nat.card H ∣ n →
      Nat.card H = n ∨ Nat.card H ∈ S)
    (hAut : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H ∈ S →
      Nat.card (MulAut H) ≤ A (Nat.card H))
    (hcap : ∀ s ∈ S, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ C s)
    (hfuel : ∀ s ∈ S, n ≤ 2 ^ fuel * s) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n +
      singleSocleLiftCharge S n fuel A C + twoSocleRowCharge n :=
  (nonsolvable_le_single_socle_add_row lo hi).trans
    (Nat.add_le_add_right (single_radical_socle_lift_bound (by omega) S A C hclass hAut hcap hfuel) _)

end Erdos1160.SeedFifteen
