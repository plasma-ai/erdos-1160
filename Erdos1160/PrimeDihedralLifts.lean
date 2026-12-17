module

public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow

@[expose] public section

namespace Erdos1160

/-- Over a dihedral quotient of order twice an odd prime, the rotation has
a lift of that prime order and a reflection lift can be chosen to invert it. -/
theorem prime_dihedral_lifts {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (π : G →* DihedralGroup p) (hπ : Function.Surjective π) (hG : Nat.card G = p * 2 ^ a) :
    ∃ r s : G, π r = .r 1 ∧ π s = .sr 0 ∧ r ^ p = 1 ∧ s * r * s⁻¹ = r⁻¹ := by
  have hp : p.Prime := Fact.out
  let ρ : DihedralGroup p := .r 1
  obtain ⟨x, hx⟩ := hπ ρ
  have hcop : (2 ^ a).Coprime (orderOf ρ) := by
    change (2 ^ a).Coprime (orderOf (DihedralGroup.r (1 : ZMod p)))
    rw [DihedralGroup.orderOf_r_one]
    exact ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_left a)
  obtain ⟨i, hi⟩ := exists_pow_eq_self_of_coprime hcop
  let r := (x ^ (2 ^ a)) ^ i
  have hr : π r = ρ := by
    change π ((x ^ (2 ^ a)) ^ i) = ρ
    rw [map_pow, map_pow, hx, hi]
  have hxpow : (x ^ (2 ^ a)) ^ p = 1 := by
    rw [← pow_mul, mul_comm, ← hG]
    exact pow_card_eq_one'
  have hrp : r ^ p = 1 := by
    dsimp only [r]
    rw [pow_right_comm, hxpow, one_pow]
  have hrne : r ≠ 1 := by
    intro he
    have h := congrArg π he
    rw [hr, map_one, DihedralGroup.one_def] at h
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (DihedralGroup.r.inj h)
  have horder : orderOf r = p := orderOf_eq_prime hrp hrne
  let R := Subgroup.zpowers r
  have hRcard : Nat.card R = p := by rw [Nat.card_zpowers, horder]
  have hRindex : R.index = 2 ^ a := by
    have h := R.card_mul_index
    rw [hRcard, hG] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hpg : IsPGroup p R := IsPGroup.of_card (n := 1) (by simpa using hRcard)
  have hdvd : ¬ p ∣ R.index := by
    rw [hRindex]
    exact fun h => hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  let P : Sylow p G := hpg.toSylow hdvd
  let C := Subgroup.zpowers ρ
  have hCcard : Nat.card C = p := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hCindex : C.index = 2 := by
    have h := C.card_mul_index
    rw [hCcard, DihedralGroup.nat_card, mul_comm 2 p] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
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
  refine ⟨r, s, hr, hsq, hrp, hinj ?_ ?_ ?_⟩
  · exact (Subgroup.mem_normalizer_iff.mp hs r).mp (Subgroup.mem_zpowers r)
  · exact R.inv_mem (Subgroup.mem_zpowers r)
  · simp [hr, hsq, ρ]

end Erdos1160
