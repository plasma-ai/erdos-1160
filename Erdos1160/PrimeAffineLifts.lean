module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow

/-!
# Lifts over a cyclic semidirect quotient

A prime-order rotation lifts to a Sylow subgroup of the same order.
The Frattini argument supplies a lift of the complement generator that normalizes it.
-/

@[expose] public section

namespace Erdos1160

private theorem affine_generator_pow (n i : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ i = Multiplicative.ofAdd (i : ZMod n) := by
  apply Multiplicative.toAdd.injective
  change i • (1 : ZMod n) = (i : ZMod n)
  rw [nsmul_eq_mul, mul_one]

/-- A cyclic rotation of odd prime order lifts to a Sylow subgroup of the same
order. A complement generator lifts to its normalizer, where the quotient
conjugation relation holds on all powers of the rotation. -/
theorem prime_affine_lifts {G : Type*} [Group G] [Finite G] {p k a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (φ : Multiplicative (ZMod k) →* MulAut (Multiplicative (ZMod p)))
    (π : G →* Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k))
    (hπ : Function.Surjective π) (hG : Nat.card G = p * 2 ^ a) :
    ∃ z s : G,
      π z = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) ∧
      π s = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod k)) ∧
      z ^ p = 1 ∧
      ∀ m n : ℕ, s ^ m * z ^ n * (s ^ m)⁻¹ =
        z ^ (Multiplicative.toAdd
          (φ (Multiplicative.ofAdd (m : ZMod k)) (Multiplicative.ofAdd (n : ZMod p)))).val := by
  have hp : p.Prime := Fact.out
  let D := Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod k)
  let ι : Multiplicative (ZMod p) →* D := SemidirectProduct.inl
  let κ : Multiplicative (ZMod k) →* D := SemidirectProduct.inr
  let ρ := ι (Multiplicative.ofAdd (1 : ZMod p))
  have hρpow : ρ ^ p = 1 := by
    rw [← map_pow, affine_generator_pow, ZMod.natCast_self]
    exact map_one ι
  have hρne : ρ ≠ 1 := by
    intro h
    have h' : ι (Multiplicative.ofAdd (1 : ZMod p)) = ι 1 := h.trans (map_one ι).symm
    exact one_ne_zero (congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective h'))
  have hρorder : orderOf ρ = p := orderOf_eq_prime hρpow hρne
  obtain ⟨x, hx⟩ := hπ ρ
  have hcop : (2 ^ a).Coprime (orderOf ρ) := by
    rw [hρorder]
    exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_left a
  obtain ⟨i, hi⟩ := exists_pow_eq_self_of_coprime hcop
  let z := (x ^ (2 ^ a)) ^ i
  have hz : π z = ρ := by
    change π ((x ^ (2 ^ a)) ^ i) = ρ
    rw [map_pow, map_pow, hx, hi]
  have hxpow : (x ^ (2 ^ a)) ^ p = 1 := by
    rw [← pow_mul, mul_comm, ← hG]
    exact pow_card_eq_one'
  have hzp : z ^ p = 1 := by
    dsimp only [z]
    rw [pow_right_comm, hxpow, one_pow]
  have hzne : z ≠ 1 := by
    intro h
    exact hρne (hz.symm.trans (h ▸ map_one π))
  have horder : orderOf z = p := orderOf_eq_prime hzp hzne
  let R := Subgroup.zpowers z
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
  let C := ι.range
  have hC : Subgroup.zpowers ρ = C := by
    apply le_antisymm
    · exact Subgroup.zpowers_le.mpr ⟨_, rfl⟩
    · rintro q ⟨v, rfl⟩
      have hv : ρ ^ v.toAdd.val = ι v := by
        rw [← map_pow, affine_generator_pow, ZMod.natCast_zmod_val]
        rfl
      rw [← hv]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  let : C.Normal := by
    change ι.range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let K := C.comap π
  let : K.Normal := inferInstance
  have hmap : R.map π = C := by rw [MonoidHom.map_zpowers, hz, hC]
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
  obtain ⟨s, hs, hsq⟩ : κ (Multiplicative.ofAdd (1 : ZMod k)) ∈
      (Subgroup.normalizer (R : Set G)).map π := by
    rw [hNmap]
    exact Subgroup.mem_top _
  have hinj : Set.InjOn π (R : Set G) := by
    intro u hu v hv huv
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    rw [map_zpow, map_zpow, hz, zpow_eq_zpow_iff_modEq, hρorder] at huv
    rwa [zpow_eq_zpow_iff_modEq, horder]
  refine ⟨z, s, hz, hsq, hzp, fun m n => hinj ?_ ?_ ?_⟩
  · exact (Subgroup.mem_normalizer_iff.mp (Subgroup.pow_mem _ hs m) _).mp
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) n)
  · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _
  · simp only [map_mul, map_inv, map_pow, hz, hsq]
    change κ _ ^ m * ι _ ^ n * (κ _ ^ m)⁻¹ = ι _ ^ _
    simp only [← map_pow, affine_generator_pow, ZMod.natCast_zmod_val, ofAdd_toAdd]
    simpa only [ι, κ, map_inv] using (SemidirectProduct.inl_aut (φ := φ)
      (Multiplicative.ofAdd (m : ZMod k)) (Multiplicative.ofAdd (n : ZMod p))).symm

end Erdos1160
