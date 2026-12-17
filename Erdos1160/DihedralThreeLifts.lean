module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow

@[expose] public section

namespace Erdos1160

/-- For a surjection onto the dihedral group of order six, a lift of the
rotation may be chosen with order three and a lift of the reflection may be
chosen to invert that rotation. -/
theorem odd_part_three_dihedral_lifts {G : Type*} [Group G] [Finite G] {a : ℕ}
    (π : G →* DihedralGroup 3) (hπ : Function.Surjective π) (hG : Nat.card G = 3 * 2 ^ a) :
    ∃ r s : G, π r = .r 1 ∧ π s = .sr 0 ∧ r ^ 3 = 1 ∧ s * r * s⁻¹ = r⁻¹ := by
  let ρ : DihedralGroup 3 := .r 1
  obtain ⟨x, hx⟩ := hπ ρ
  let k := (4 : ℕ) ^ a
  let r := x ^ k
  have hk : (k : ZMod 3) = 1 := by
    change ((4 ^ a : ℕ) : ZMod 3) = 1
    rw [Nat.cast_pow, show ((4 : ℕ) : ZMod 3) = 1 by decide, one_pow]
  have hr : π r = ρ := by
    change π (x ^ k) = ρ
    rw [map_pow, hx]
    change DihedralGroup.r (1 : ZMod 3) ^ k = DihedralGroup.r (1 : ZMod 3)
    rw [DihedralGroup.r_pow, one_mul, hk]
  have hr3 : r ^ 3 = 1 := by
    dsimp only [r]
    rw [← pow_mul, mul_comm k 3]
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply (orderOf_dvd_natCard x).trans
    rw [hG]
    exact Nat.mul_dvd_mul_left 3 (pow_dvd_pow_of_dvd (by decide : (2 : ℕ) ∣ 4) a)
  have hrne : r ≠ 1 := by
    intro he
    have h := congrArg π he
    rw [hr, map_one, DihedralGroup.one_def] at h
    exact (by decide : (1 : ZMod 3) ≠ 0) (DihedralGroup.r.inj h)
  have hprime : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨hprime⟩
  have horder : orderOf r = 3 := orderOf_eq_prime hr3 hrne
  let R := Subgroup.zpowers r
  have hRcard : Nat.card R = 3 := by rw [Nat.card_zpowers, horder]
  have hRindex : R.index = 2 ^ a := by
    have h := R.index_mul_card
    rw [hRcard, hG] at h
    omega
  have hpg : IsPGroup 3 R := IsPGroup.of_card (n := 1) (by simpa using hRcard)
  have hdvd : ¬ 3 ∣ R.index := by
    rw [hRindex]
    exact fun h => (by decide : ¬ 3 ∣ (2 : ℕ)) (hprime.dvd_of_dvd_pow h)
  let P : Sylow 3 G := hpg.toSylow hdvd
  let C := Subgroup.zpowers ρ
  have hCcard : Nat.card C = 3 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hCindex : C.index = 2 := by
    have h := C.index_mul_card
    rw [hCcard, DihedralGroup.nat_card] at h
    omega
  let : C.Normal := Subgroup.normal_of_index_eq_two hCindex
  let K := C.comap π
  let : K.Normal := inferInstance
  have hmap : R.map π = C := by rw [MonoidHom.map_zpowers, hr]
  have hRK : R ≤ K := Subgroup.map_le_iff_le_comap.mp hmap.le
  have htop : Subgroup.normalizer (R : Set G) ⊔ K = ⊤ := P.normalizer_sup_eq_top' hRK
  have hKmap : K.map π = C := by
    change (C.comap π).map π = C
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr hπ, top_inf_eq]
  have hKN : K.map π ≤ (Subgroup.normalizer (R : Set G)).map π := by
    rw [hKmap, ← hmap]
    exact Subgroup.map_mono Subgroup.le_normalizer
  have hNmap : (Subgroup.normalizer (R : Set G)).map π = ⊤ := by
    have h := congrArg (Subgroup.map π) htop
    rwa [Subgroup.map_sup, sup_of_le_left hKN, Subgroup.map_top_of_surjective π hπ] at h
  obtain ⟨s, hs, hsq⟩ : DihedralGroup.sr 0 ∈ (Subgroup.normalizer (R : Set G)).map π := by
    rw [hNmap]
    exact Subgroup.mem_top _
  have hinj : Set.InjOn π (R : Set G) := by
    intro u hu v hv huv
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    rw [map_zpow, map_zpow, hr, zpow_eq_zpow_iff_modEq, DihedralGroup.orderOf_r_one] at huv
    rwa [zpow_eq_zpow_iff_modEq, horder]
  refine ⟨r, s, hr, hsq, hr3, hinj ?_ ?_ ?_⟩
  · exact (Subgroup.mem_normalizer_iff.mp hs r).mp (Subgroup.mem_zpowers r)
  · exact R.inv_mem (Subgroup.mem_zpowers r)
  · simp [hr, hsq, ρ]

end Erdos1160

/-- info: 'Erdos1160.odd_part_three_dihedral_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_three_dihedral_lifts
