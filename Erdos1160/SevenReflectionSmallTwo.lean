module

public import Erdos1160.SevenReflectionObstruction
import all Erdos1160.SevenReflectionObstruction
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Inversion of order-seven automorphisms on small abelian groups

The image of the map `x ↦ τ x / x` has order eight when the group
order divides thirty-two and `τ` has order seven. An inverter would
restrict to an involution on that image, which is impossible.
-/

@[expose] public section

open MulAction

namespace Erdos1160

private def restrictSevenAut {K : Type*} [Group K] [Finite K]
    (a : MulAut K) (D : Subgroup K) (h : ∀ x ∈ D, a x ∈ D) : MulAut D :=
  (a.subgroupMap D).trans (MulEquiv.subgroupCongr
    (Subgroup.eq_of_le_of_card_ge (by
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx) (Nat.card_congr (a.subgroupMap D).toEquiv).le))

private theorem restrictSevenAut_apply {K : Type*} [Group K] [Finite K]
    (a : MulAut K) (D : Subgroup K) (h : ∀ x ∈ D, a x ∈ D) (x : D) :
    (restrictSevenAut a D h x : K) = a x := rfl

private theorem restrictSevenAut_pow_apply {K : Type*} [Group K] [Finite K]
    (a : MulAut K) (D : Subgroup K) (h : ∀ x ∈ D, a x ∈ D) (n : ℕ) (x : D) :
    (((restrictSevenAut a D h) ^ n) x : K) = (a ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ih, restrictSevenAut_apply]

private theorem restrictSevenAut_inv_apply {K : Type*} [Group K] [Finite K]
    (a : MulAut K) (D : Subgroup K) (h : ∀ x ∈ D, a x ∈ D) (x : D) :
    (((restrictSevenAut a D h)⁻¹) x : K) = a⁻¹ x := by
  apply a.injective
  rw [MulAut.apply_inv_self, ← restrictSevenAut_apply a D h, MulAut.apply_inv_self]

private theorem seven_inverter_involutive_on_eight {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 8) {τ σ : MulAut K} (hτ : orderOf τ = 7)
    (hconj : MulAut.conj σ τ = τ⁻¹) : σ ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  change σ (σ x) = x
  by_cases hx : x = 1
  · simp [hx]
  have hσx : σ x ≠ 1 := fun h => hx (σ.injective (h.trans (map_one σ).symm))
  have horbit := (seven_automorphism_regular hK hτ x hx).2
  obtain ⟨a, ha⟩ := mem_orbit_iff.mp (show σ x ∈ orbit (Subgroup.zpowers τ) x from
    horbit.symm ▸ hσx)
  change (a : MulAut K) x = σ x at ha
  have hca : MulAut.conj σ (a : MulAut K) = (a : MulAut K)⁻¹ := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
    rw [← hm, map_zpow, hconj, inv_zpow]
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hca
  calc
    σ (σ x) = (σ * (a : MulAut K)) x := by rw [MulAut.mul_apply, ha]
    _ = ((a : MulAut K)⁻¹ * σ) x := by rw [hca]
    _ = x := by rw [MulAut.mul_apply, ← ha, MulAut.inv_apply_self]

/-- An order-seven automorphism cannot be inverted on an abelian group
whose order divides thirty-two. -/
theorem no_seven_inversion_on_small_two_of_dvd_thirty_two {K : Type*} [Group K] [Finite K]
    [IsMulCommutative K] (hK : Nat.card K ∣ 32)
    {τ σ : MulAut K} (hτ : orderOf τ = 7) (hconj : MulAut.conj σ τ = τ⁻¹) : False := by
  let : CommGroup K := { ‹Group K› with mul_comm := mul_comm' }
  let A := Subgroup.zpowers τ
  have hA : Nat.card A = 7 := (Nat.card_zpowers τ).trans hτ
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hgroup : IsPGroup 7 A := IsPGroup.of_card (n := 1) (by simpa using hA)
  let f : K →* K :=
    { toFun := fun x => τ x / x
      map_one' := by simp
      map_mul' := fun x y => by rw [map_mul, mul_div_mul_comm] }
  have hf : f.ker = FixedPoints.subgroup A K := by
    ext x
    rw [FixedPoints.mem_subgroup A K x]
    constructor
    · intro hx a
      change τ x / x = 1 at hx
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.property
      change (a : MulAut K) x = x
      rw [← hm]
      exact mem_fixedBy_zpow (show x ∈ fixedBy K τ from div_eq_one.mp hx) m
    · intro hx
      change τ x / x = 1
      exact div_eq_one.mpr (hx ⟨τ, Subgroup.mem_zpowers τ⟩)
  have hmod := hgroup.card_modEq_card_fixedPoints K
  change Nat.card K % 7 = Nat.card (FixedPoints.subgroup A K) % 7 at hmod
  rw [← hf] at hmod
  have hkerlt : Nat.card f.ker < Nat.card K := by
    apply lt_of_not_ge
    intro h
    have he := f.ker.eq_top_of_le_card h
    have hτone : τ = 1 := MulEquiv.ext fun x => by
      have hx : x ∈ f.ker := he ▸ Subgroup.mem_top x
      exact div_eq_one.mp hx
    simp [hτone] at hτ
  have hpos : 0 < Nat.card f.ker := Nat.card_pos
  have hdiv : Nat.card f.ker ∣ Nat.card K := f.ker.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range f
  have hcases : Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 4 ∨
      Nat.card K = 8 ∨ Nat.card K = 16 ∨ Nat.card K = 32 := by
    obtain ⟨d, hd, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card K ∣ 2 ^ 5 from hK)
    rw [hc]
    interval_cases d <;> decide
  have hcounts : Nat.card f.ker ≤ 4 ∧ Nat.card f.range = 8 := by
    rcases hcases with hc | hc | hc | hc | hc | hc
    · omega
    · omega
    · omega
    · have hF : Nat.card f.ker = 1 := by omega
      rw [hF, hc] at hprod
      omega
    · have hF : Nat.card f.ker = 2 ∨ Nat.card f.ker = 9 := by omega
      have hF2 := hF.resolve_right (fun h => (by decide : ¬ 9 ∣ 16) (h ▸ hc ▸ hdiv))
      rw [hF2, hc] at hprod
      omega
    · have hcert : ∀ j : Fin 32, (j : ℕ) ∣ 32 → 32 % 7 = (j : ℕ) % 7 → (j : ℕ) = 4 := by
        decide +kernel
      rw [hc] at hdiv hmod
      have hF4 : Nat.card f.ker = 4 :=
        hcert ⟨Nat.card f.ker, hkerlt.trans_eq hc⟩ hdiv hmod
      rw [hF4, hc] at hprod
      omega
  let D := f.range
  have hτD (x : K) (hx : x ∈ D) : τ x ∈ D := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨τ y, (map_div τ (τ y) y).symm⟩
  have hστ : σ * τ = τ⁻¹ * σ := by
    rwa [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hconj
  have hσD (x : K) (hx : x ∈ D) : σ x ∈ D := by
    obtain ⟨y, rfl⟩ := hx
    have h := D.inv_mem (show f ((τ⁻¹ : MulAut K) (σ y)) ∈ D from ⟨_, rfl⟩)
    change (τ ((τ⁻¹ : MulAut K) (σ y)) / (τ⁻¹ : MulAut K) (σ y))⁻¹ ∈ D at h
    rw [MulAut.apply_inv_self, inv_div] at h
    change σ (τ y / y) ∈ D
    rw [map_div, ← MulAut.mul_apply, hστ, MulAut.mul_apply]
    exact h
  let t := restrictSevenAut τ D hτD
  let s := restrictSevenAut σ D hσD
  have htpow : t ^ 7 = 1 := MulEquiv.ext fun x => Subtype.ext <| by
    rw [restrictSevenAut_pow_apply]
    exact DFunLike.congr_fun (hτ ▸ pow_orderOf_eq_one τ) (x : K)
  have htne : t ≠ 1 := by
    intro ht
    have hle : D ≤ f.ker := by
      intro x hx
      have he := congrArg (fun e : MulAut D => (e ⟨x, hx⟩ : K)) ht
      change τ x = x at he
      exact div_eq_one.mpr he
    have hd := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
    change Nat.card f.range ≤ Nat.card f.ker at hd
    omega
  have ht : orderOf t = 7 := orderOf_eq_prime htpow htne
  have hst : MulAut.conj s t = t⁻¹ := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    simp only [MulAut.mul_apply, s, t, restrictSevenAut_apply, restrictSevenAut_inv_apply]
    exact DFunLike.congr_fun hστ (x : K)
  exact no_dihedral_seven_action_on_eight hcounts.2 ht
    (seven_inverter_involutive_on_eight hcounts.2 ht hst) hst

/-- An order-seven automorphism cannot be inverted on an abelian group
whose order divides sixteen. -/
theorem no_seven_inversion_on_small_two {K : Type*} [Group K] [Finite K]
    [IsMulCommutative K] (hK : Nat.card K ∣ 16)
    {τ σ : MulAut K} (hτ : orderOf τ = 7) (hconj : MulAut.conj σ τ = τ⁻¹) : False :=
  no_seven_inversion_on_small_two_of_dvd_thirty_two
    (hK.trans (by decide : (16 : ℕ) ∣ 32)) hτ hconj

/-- info: 'Erdos1160.no_seven_inversion_on_small_two_of_dvd_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_seven_inversion_on_small_two_of_dvd_thirty_two

/-- info: 'Erdos1160.no_seven_inversion_on_small_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_seven_inversion_on_small_two

end Erdos1160
