module

public import Erdos1160.OrderThreeHundredTwentySylow
import all Erdos1160.OrderThreeHundredTwentySylow

import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Sylow coordinates at order 1280

The quotient by the Sylow two core has a cyclic rotation subgroup
and a cyclic complement. Frattini's argument chooses the complement
lift in the rotation normalizer.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory Subgroup

local instance order1280PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order1280PrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- When neither Sylow subgroup is normal, a group of order 1280 has
coordinates in its Sylow two core, a rotation of order five, and a
normalizer lift of the quotient complement of order two or four. -/
theorem order1280_mixed_coordinates {G : FiniteGrp.{0}}
    (hG : Nat.card G = 1280) (h5 : ¬ HasNormalPrime 5 G) (h2 : ¬ HasNormalSylowTwo G) :
    ∃ (K : Subgroup G) (hK : K.Normal) (d : ℕ) (r b : G) (e : Fin 5),
      (d = 2 ∨ d = 4) ∧ Nat.card K * (5 * d) = 1280 ∧ orderOf r = 5 ∧
        b * r * b⁻¹ = r ^ e.val ∧ b ^ d ∈ K ∧
        Function.Bijective (fun t : K × Fin 5 × Fin d =>
          (t.1 : G) * r ^ t.2.1.val * b ^ t.2.2.val) ∧
        (@MulAut.conjNormal G _ K hK r) ≠ 1 := by
  classical
  let T : Sylow 2 G := default
  let K := T.normalCore
  let Q := G ⧸ K
  let π : G →* Q := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  obtain ⟨a, _, ha, hQa, hKa, q, _, hq0, hq1⟩ := small_prime_sylow_core_quotient_generators T
    (p := 5) (a := 8) (Or.inl rfl) hG (fun h => h2 ⟨T, h⟩)
  let d := 2 ^ a
  have hd : d = 2 ∨ d = 4 := by rcases ha with rfl | rfl <;> decide
  have hq0' : orderOf (q 0) = d := hq0
  have hcop : Nat.Coprime 5 d := by rcases hd with h | h <;> rw [h] <;> decide
  have hQ : Nat.card Q = 5 * d := hQa.trans (Nat.mul_comm _ _)
  have hK : Nat.card K * (5 * d) = 1280 := by
    rw [← hQ, ← K.index_eq_card, K.card_mul_index, hG]
  have hK' : Nat.card K = 64 ∨ Nat.card K = 128 := by
    rcases hd with hd' | hd' <;> rw [hd'] at hK <;> omega
  obtain ⟨x, hx⟩ := hπ (q 1)
  let r := x ^ 256
  have hr : π r = q 1 := by
    change π (x ^ 256) = q 1
    rw [map_pow, hx, ← pow_mod_orderOf (q 1) 256, hq1]
    norm_num
  have hr5 : r ^ 5 = 1 := by
    change (x ^ 256) ^ 5 = 1
    rw [← pow_mul, show 256 * 5 = 1280 by decide, ← hG, pow_card_eq_one']
  have hro : orderOf r = 5 := orderOf_eq_prime hr5 (fun h => by
    have h' : q 1 = 1 := hr ▸ (show π r = 1 from by rw [h, map_one])
    rw [h', orderOf_one] at hq1
    omega)
  let R := zpowers r
  have hR : Nat.card R = 5 := (Nat.card_zpowers r).trans hro
  have hRidx : R.index = 256 := by
    have hh := R.card_mul_index
    rw [hR, hG] at hh
    omega
  have hRp : IsPGroup 5 R := IsPGroup.of_card (n := 1) (by simpa using hR)
  let P : Sylow 5 G := hRp.toSylow (by rw [hRidx]; decide)
  let H := normalizer (R : Set G)
  have hcount : Nat.card (Sylow 5 G) = 16 ∨ Nat.card (Sylow 5 G) = 256 := by
    have hdiv : Nat.card (Sylow 5 G) ∣ 2 ^ 8 := by
      simpa only [show P.index = 256 from hRidx, Nat.reducePow] using P.card_dvd_index
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    have hm := card_sylow_modEq_one (p := 5) (G := G)
    change Nat.card (Sylow 5 G) % 5 = 1 at hm
    rw [he] at hm
    have hkne : k ≠ 0 := by
      intro h
      rw [h, pow_zero] at he
      let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
      exact h5 ⟨P, P.normal_of_subsingleton, hR⟩
    have hke : k = 4 ∨ k = 8 := by interval_cases k <;> norm_num at *
    rcases hke with h | h
    · exact Or.inl (by simpa only [h, Nat.reducePow] using he)
    · exact Or.inr (by simpa only [h, Nat.reducePow] using he)
  have hHidx : H.index = 16 ∨ H.index = 256 := by
    have he : H.index = Nat.card (Sylow 5 G) := P.card_eq_index_normalizer.symm
    rwa [he]
  have hH : Nat.card H = 80 ∨ Nat.card H = 5 := by
    have hh := H.card_mul_index
    rw [hG] at hh
    rcases hHidx with hi | hi <;> rw [hi] at hh <;> omega
  let C := zpowers (q 1)
  let : C.Normal := normal_of_card_five_mul_small hd hQ (q 1) hq1
  let L := C.comap π
  let : L.Normal := inferInstance
  have hmap : R.map π = C := by dsimp only [R, C]; rw [MonoidHom.map_zpowers, hr]
  have hRL : R ≤ L := Subgroup.map_le_iff_le_comap.mp hmap.le
  have htop : H ⊔ L = ⊤ := P.normalizer_sup_eq_top' hRL
  have hLmap : L.map π = C := by
    change (C.comap π).map π = C
    rw [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr hπ, top_inf_eq]
  have hLH : L.map π ≤ H.map π := by
    rw [hLmap, ← hmap]
    exact Subgroup.map_mono Subgroup.le_normalizer
  have hHmap : H.map π = ⊤ := by
    have h := congrArg (Subgroup.map π) htop
    rwa [Subgroup.map_sup, sup_of_le_left hLH, Subgroup.map_top_of_surjective π hπ] at h
  obtain ⟨b, hb, hbq⟩ : q 0 ∈ H.map π := by rw [hHmap]; exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r ^ k = b * r * b⁻¹ := by
    have hmem : b * r * b⁻¹ ∈ R :=
      (Subgroup.mem_normalizer_iff.mp hb r).mp (mem_zpowers r)
    exact (Submonoid.mem_powers_iff _ _).mp
      ((isOfFinOrder_of_finite r).mem_powers_iff_mem_zpowers.mpr hmem)
  let e : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by decide)⟩
  have he : b * r * b⁻¹ = r ^ e.val := by
    change _ = r ^ (k % 5)
    rw [← hro, pow_mod_orderOf, hk]
  have hbK : b ^ d ∈ K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (b ^ d) = 1
    rw [map_pow, hbq, ← hq0', pow_orderOf_eq_one]
  have hact : (MulAut.conjNormal r : MulAut K) ≠ 1 := by
    intro h
    have hKH : K ≤ H := by
      refine le_trans ?_ (Subgroup.centralizer_le_normalizer (R : Set G))
      change K ≤ Subgroup.centralizer ((zpowers r : Subgroup G) : Set G)
      rw [Subgroup.le_centralizer_iff, Subgroup.zpowers_le]
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hy' := congrArg (fun u : MulAut K => (u (⟨y, hy⟩ : K) : G)) h
      change r * y * r⁻¹ = y at hy'
      exact (mul_inv_eq_iff_eq_mul.mp hy').symm
    have hdiv := Subgroup.card_dvd_of_le hKH
    rcases hH with hH | hH <;> rcases hK' with hK' | hK' <;>
      rw [hH, hK'] at hdiv <;> norm_num at hdiv
  have hinj : Function.Injective (fun t : K × Fin 5 × Fin d =>
      (t.1 : G) * r ^ t.2.1.val * b ^ t.2.2.val) := by
    rintro ⟨u, i, j⟩ ⟨v, k, l⟩ h
    have hq := congrArg π h
    have hu : π u = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
    have hv : π v = 1 := (QuotientGroup.eq_one_iff _).mpr v.property
    change π ((u : G) * r ^ i.val * b ^ j.val) =
      π ((v : G) * r ^ k.val * b ^ l.val) at hq
    simp only [map_mul, map_pow, hu, hv, one_mul, hr, hbq] at hq
    have hcoords := pow_mul_pow_injective_of_coprime (q 1) (q 0) hq1 hq0 hcop
      (a₁ := (i,j)) (a₂ := (k,l)) hq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hcoords
    change (u : G) * r ^ i.val * b ^ j.val = (v : G) * r ^ i.val * b ^ j.val at h
    exact Prod.ext (Subtype.ext (mul_right_cancel (mul_right_cancel h))) rfl
  have hbij := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by simpa only [Nat.card_prod, Nat.card_fin, hG] using hK⟩
  exact ⟨K, inferInstance, d, r, b, e, hd, hK, hro, he, hbK, hbij, hact⟩

/-- info: 'Erdos1160.order1280_mixed_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1280_mixed_coordinates

end Erdos1160
