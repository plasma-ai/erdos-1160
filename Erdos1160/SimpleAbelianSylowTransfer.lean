module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Transfer

import Mathlib.GroupTheory.IndexNormal

/-!
# Abelian Sylow subgroups in finite simple groups

Fusion of elements of an abelian Sylow subgroup is controlled by its
normalizer. Transfer excludes nonidentity elements fixed by the normalizer.
-/

@[expose] public section

open scoped IsMulCommutative

namespace Erdos1160

/-- A proper abelian Sylow subgroup of a finite simple group has no
nonidentity element centralized by its whole normalizer. -/
theorem eq_one_of_centralizes_abelian_sylow_normalizer {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsMulCommutative P]
    (hP : (P : Subgroup G) ≠ ⊤) {x : G} (hx : x ∈ P)
    (hcentral : x ∈ Subgroup.centralizer (Subgroup.normalizer (P : Set G) : Set G)) : x = 1 := by
  let f : G →* P := MonoidHom.transfer (MonoidHom.id P)
  have hker : f.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with he | he
    · have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp he)
      exact False.elim (hP (P.toSubgroup.eq_top_of_card_eq
        (Nat.le_antisymm (Subgroup.card_le_card_group (P : Subgroup G)) hle)))
    · exact he
  have hkey (k : ℕ) (g : G) (hg : g⁻¹ * x ^ k * g ∈ P) : g⁻¹ * x ^ k * g = x ^ k := by
    obtain ⟨n, hn, he⟩ := P.conj_eq_normalizer_conj_of_mem (x ^ k) g (P.pow_mem hx k) hg
    exact he.trans ((show Commute n x from hcentral n hn).pow_right k).inv_mul_cancel
  have hfx : f x = 1 := MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top x)
  have ht : f x = (⟨x, hx⟩ : P) ^ P.index := by
    change MonoidHom.transfer (MonoidHom.id P) x = _
    rw [MonoidHom.transfer_eq_pow _ _ hkey]
    rfl
  have hpow : (⟨x, hx⟩ : P) ^ P.index = 1 := ht.symm.trans hfx
  let e := P.isPGroup'.powEquiv' P.not_dvd_index
  have hne : e (⟨x, hx⟩ : P) = e 1 := by
    change (⟨x, hx⟩ : P) ^ P.index = (1 : P) ^ P.index
    rw [hpow, one_pow]
  exact congrArg Subtype.val (e.injective hne)

/-- If an abelian Sylow subgroup has index two in its normalizer, an
involution outside it acts by inversion on it. -/
theorem sylow_abelian_normalizer_involution_inverts {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsMulCommutative P]
    (hP : (P : Subgroup G) ≠ ⊤)
    (hcard : Nat.card (Subgroup.normalizer (P : Set G)) = 2 * Nat.card P)
    {t : G} (htN : t ∈ Subgroup.normalizer (P : Set G)) (htP : t ∉ P)
    (ht : t * t = 1) {x : G} (hx : x ∈ P) : t * x * t⁻¹ = x⁻¹ := by
  let N := Subgroup.normalizer (P : Set G)
  let K := (P : Subgroup G).subgroupOf N
  let z := t * x * t⁻¹
  let y := x * z
  have hz : z ∈ P := ((Subgroup.mem_normalizer_iff.mp htN) x).mp hx
  have hy : y ∈ P := P.mul_mem hx hz
  have hcomm (a : G) (ha : a ∈ P) : Commute a y := by
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : P) ⟨y, hy⟩)
  have hswap : t * z * t⁻¹ = x := by
    dsimp [z]
    calc
      t * (t * x * t⁻¹) * t⁻¹ = (t * t) * x * (t * t)⁻¹ := by group
      _ = x := by rw [ht, one_mul, inv_one, mul_one]
  have hty : Commute t y := by
    change t * y = y * t
    rw [← mul_inv_eq_iff_eq_mul, show t * y * t⁻¹ = z * (t * z * t⁻¹) by
      dsimp [y, z]
      group, hswap]
    exact congrArg Subtype.val (mul_comm (⟨z, hz⟩ : P) ⟨x, hx⟩)
  have hKcard : Nat.card K = Nat.card P :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
  have hKi : K.index = 2 := by
    have h := K.card_mul_index
    rw [hKcard, hcard] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans (Nat.mul_comm 2 _))
  have hCoatom := Subgroup.isCoatom_of_index_prime (H := K) (by rw [hKi]; decide)
  let L := (Subgroup.centralizer ({y} : Set G)).subgroupOf N
  have hKL : K ≤ L := fun a ha => Subgroup.mem_centralizer_singleton_iff.mpr (hcomm a ha)
  have htL : (⟨t, htN⟩ : N) ∈ L := Subgroup.mem_centralizer_singleton_iff.mpr hty
  have hLt : K < L := lt_of_le_of_ne hKL fun he => by
    apply htP
    change (⟨t, htN⟩ : N) ∈ K
    rwa [he]
  have hL := hCoatom.2 L hLt
  have hyC : y ∈ Subgroup.centralizer (N : Set G) := by
    intro a ha
    have haL : (⟨a, ha⟩ : N) ∈ L := hL.symm ▸ Subgroup.mem_top _
    exact Subgroup.mem_centralizer_singleton_iff.mp haL
  have hy1 := eq_one_of_centralizes_abelian_sylow_normalizer P hP hy hyC
  exact eq_inv_of_mul_eq_one_right hy1

end Erdos1160

/-- info: 'Erdos1160.sylow_abelian_normalizer_involution_inverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_abelian_normalizer_involution_inverts
